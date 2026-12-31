/*
 Copyright 2026 Alain Dargelas

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

 http://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
 */

// Cygwin (MSYS2's runtime) declares pthread_getattr_np only for
// _GNU_SOURCE, which strict -std=c++NN leaves undefined; it must precede
// every system header.
#if defined(__CYGWIN__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "Surelog/SourceCompile/RdParser/RdParserBase.h"

#include <antlr4-runtime.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <utility>
#include <vector>

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#elif defined(__linux__) || defined(__APPLE__) || defined(__CYGWIN__)
#include <pthread.h>
#endif

namespace SURELOG::rd {

namespace {
// The bit words of a grammar's token sets, computed once per grammar.
const std::vector<uint64_t>& setWords(
    const std::vector<std::vector<size_t>>& sets, size_t words) {
  static std::mutex mutex;
  static std::map<const void*, std::vector<uint64_t>> cache;
  std::scoped_lock<std::mutex> lock(mutex);
  auto it = cache.find(&sets);
  if (it != cache.end()) return it->second;
  std::vector<uint64_t> bits(sets.size() * words, 0);
  for (size_t s = 0; s < sets.size(); ++s) {
    for (size_t type : sets[s]) {
      const size_t bit = (type == antlr4::Token::EOF) ? 0 : type;
      bits[s * words + bit / 64] |= uint64_t{1} << (bit % 64);
    }
  }
  return cache.emplace(&sets, std::move(bits)).first->second;
}

// Address below which the current thread's stack must not grow, keeping a
// safety margin for the frames the parse does not count (listeners called
// later run on a fresh stack; this is only the parse itself).
// The lowest address of the calling thread's stack, 0 when the platform
// does not say.  A thread's stack does not move, so it is read once per
// thread (on the Linux main thread pthread_getattr_np parses
// /proc/self/maps).
uintptr_t threadStackLow() {
  thread_local uintptr_t low = 0;
  thread_local bool known = false;
  if (known) return low;
  known = true;
#if defined(_WIN32)
  // The whole reserve (the executables link with a 64MB stack); the guard
  // pages at its bottom are inside the margin kept below.
  ULONG_PTR lowLimit = 0;
  ULONG_PTR highLimit = 0;
  GetCurrentThreadStackLimits(&lowLimit, &highLimit);
  low = static_cast<uintptr_t>(lowLimit);
#elif defined(__APPLE__)
  const pthread_t self = pthread_self();
  const uintptr_t top =
      reinterpret_cast<uintptr_t>(pthread_get_stackaddr_np(self));
  const size_t size = pthread_get_stacksize_np(self);
  if (top > size) low = top - size;
#elif defined(__linux__) || defined(__CYGWIN__)
  pthread_attr_t attr;
  if (pthread_getattr_np(pthread_self(), &attr) == 0) {
    void* addr = nullptr;
    size_t size = 0;
    if (pthread_attr_getstack(&attr, &addr, &size) == 0 && addr != nullptr)
      low = reinterpret_cast<uintptr_t>(addr);
    pthread_attr_destroy(&attr);
  }
#endif
  return low;
}

// A rule entry with escapes (bit 62 of its value) has a companion entry,
// the index of its range of escapes in m_escRanges; so has every entry of
// a check or probe that escaped.
constexpr uint64_t kCompanionBit = uint64_t{1} << 47;
constexpr int64_t kEscapesBit = int64_t{1} << 62;
// Entries of a rule under one key, in bits 41-46 of its second half.
constexpr uint64_t kVariants = 64;
// Escapes evaluated inside escapes, at most.
constexpr int kMaxEscapeDepth = 32;
// The escapes of an entry are asked again for a hit only this deep in
// escape evaluations; deeper, the entry is computed again.  Asking them
// parses the continuation in this context, and inside it the hits ask
// theirs: on a long statement list each would nest the next ones.
constexpr int kMaxReaskDepth = 2;
std::pair<uint64_t, uint64_t> companionKey(
    const std::pair<uint64_t, uint64_t>& key) {
  return {key.first ^ 0x6A09E667F3BCC909ULL, key.second | kCompanionBit};
}
bool isCompanion(uint64_t k2) { return (k2 & kCompanionBit) != 0; }

uintptr_t stackLowLimit(size_t overrideBudget) {
  char probe = 0;
  const uintptr_t here = reinterpret_cast<uintptr_t>(&probe);
  constexpr size_t kMargin = 256 * 1024;
  if (overrideBudget != 0) return here - overrideBudget;
  size_t available = 1024 * 1024;  // conservative default
  const uintptr_t low = threadStackLow();
  if (low != 0 && here > low) available = here - low;
  if (available <= 2 * kMargin) return here - available / 2;
  return here - (available - kMargin);
}
}  // namespace

RdParserBase::Shared* RdParserBase::sharedFor(const void* grammar) {
  thread_local std::map<const void*, std::unique_ptr<Shared>> shared;
  std::unique_ptr<Shared>& p = shared[grammar];
  if (!p) p = std::make_unique<Shared>();
  return p.get();
}

RdParserBase::RdParserBase(antlr4::TokenStream* tokens,
                           const std::vector<std::vector<size_t>>& sets,
                           const std::vector<RdSite>& sites,
                           size_t tokenCapacity)
    : m_tokens(tokens),
      m_sites(sites),
      m_capacity(tokenCapacity),
      m_words((tokenCapacity + 63) / 64),
      m_sh(sharedFor(&sets)) {
  m_setWords = setWords(sets, m_words).data();
}

RdParserBase::~RdParserBase() = default;

bool RdParserBase::beginParse(bool retry) {
  m_toks.clear();
  m_types.clear();
  const size_t n = m_tokens->size();
  for (size_t i = 0; i < n; ++i) {
    antlr4::Token* t = m_tokens->get(i);
    if (t->getChannel() != antlr4::Token::DEFAULT_CHANNEL) continue;
    if (!m_deleted.empty() && m_deleted.count(t->getTokenIndex()) != 0)
      continue;
    m_toks.push_back(t);
    m_types.push_back(t->getType());
    if (t->getType() == antlr4::Token::EOF) break;
  }
  if (m_toks.empty() || m_types.back() != antlr4::Token::EOF) return false;
  m_pos = 0;
  m_build = true;
  m_abort = false;
  m_stop = false;
  m_ll2 = std::getenv("SURELOG_RDPARSER_NOLL2") == nullptr;
  m_tooDeep = false;
  m_overBudget = false;
  m_work = 0;
  m_budget = m_budgetOn ? m_budgetFloor + m_budgetPerToken * m_types.size()
                        : ~uint64_t{0};
  if (m_budget == 0) {
    m_overBudget = true;
    return false;
  }
  m_matchedEOF = false;
  m_failPos = ~size_t{0};
  m_consumedEnd = 0;
  m_horizonHits = 0;
  m_buildHits = 0;
  m_checkDepth = 0;
  m_root = nullptr;
  if (retry) {
    // Rule entries carry the hit flag in bit 63, probe entries in bit 4
    // (16), check entries in bit 2 (4); the second half of a key says
    // which: bit 61 a check, bit 60 or 59 a probe, else a rule.
    m_memo.filter([](const FlatMemo::Key& key, int64_t value) {
      const uint64_t k2 = key.second;
      const uint64_t v = static_cast<uint64_t>(value);
      bool hit;
      if ((k2 >> 61) == 1)
        hit = (v & 4) != 0;
      else if ((k2 >> 59) != 0 && (k2 >> 61) == 0)
        hit = (v & 16) != 0;
      else
        hit = (v >> 63) != 0;
      return !hit;
    });
  } else {
    m_memo.clear();
    m_escTable.clear();
    m_escRanges.clear();
  }
  m_escLow = ~size_t{0};
  m_escDepth = 0;
  m_memoLimit = size_t{1} << 15;
  // The cache keeps what earlier files taught it, up to a bound.
  if (m_sh->predTypes.size() > (size_t{1} << 22)) {
    m_sh->pred.clear();
    m_sh->predTypes.clear();
  }
  m_predOn =
      !m_noPredCache && std::getenv("SURELOG_RDPARSER_NOPREDCACHE") == nullptr;
  m_look = 0;
  m_textPreds = 0;
  m_frames.clear();
  m_horizon = ~size_t{0};
  m_truncations = 0;
  m_lowWater = ~size_t{0};
  m_trace = std::getenv("SURELOG_RDPARSER_TRACE") != nullptr;
  m_horizonTokens = 32;
  if (const char* h = std::getenv("SURELOG_RDPARSER_HORIZON"))
    m_horizonTokens = std::strtoul(h, nullptr, 10);
  if (m_sh->dynWords.empty()) {
    const std::vector<uint64_t> empty(m_words, 0);
    internDynSet(empty.data());  // id 0: what follows the start rule
  }
  m_frames.push_back(Frame{kNoSite, 0, 0, 0});
  m_arena.clear();
  m_stackLow = stackLowLimit(m_stackBudgetOverride);
  return true;
}

void RdParserBase::trace(size_t pos, int nv, const int* viable,
                         const size_t* ends, int k, bool ok) const {
  std::string line = "RDTRACE at '" + tokAt(pos)->getText() + "'@" +
                     std::to_string(tokAt(pos)->getLine()) + ":" +
                     std::to_string(tokAt(pos)->getCharPositionInLine()) +
                     " build=" + std::to_string(m_build) +
                     " horizon=" + std::to_string(m_horizon) + " viable:";
  for (int i = 0; i < nv; ++i) {
    line += " " + std::to_string(viable[i]) + "->'" +
            tokAt(ends[i])->getText() + "'";
  }
  line += " checked " + std::to_string(viable[k]) + (ok ? " ok" : " FAILED");
  fprintf(stderr, "%s\n", line.c_str());
}

RdParserBase::Frame RdParserBase::popFrameForContinuation() {
  Frame f = m_frames.back();
  m_frames.pop_back();
  if (m_frames.size() < m_lowWater) m_lowWater = m_frames.size();
  return f;
}

void RdParserBase::keepOnlyEof() {
  m_toks.erase(m_toks.begin(), m_toks.end() - 1);
  m_types.erase(m_types.begin(), m_types.end() - 1);
}

size_t RdParserBase::failurePos() const {
  if (m_failPos == ~size_t{0}) return ~size_t{0};
  return std::max(m_failPos, m_consumedEnd);
}

antlr4::Token* RdParserBase::failureToken() const {
  const size_t pos = failurePos();
  if (pos == ~size_t{0} || m_toks.empty()) return nullptr;
  return tokAt(pos);
}

std::string RdParserBase::syntaxErrorMessage(antlr4::Token* t) {
  if (t->getType() == antlr4::Token::EOF) return "unexpected end of file";
  std::string msg = "unexpected '";
  for (char ch : t->getText()) {
    switch (ch) {
      case '\n':
        msg += "\\n";
        break;
      case '\r':
        msg += "\\r";
        break;
      case '\t':
        msg += "\\t";
        break;
      default:
        msg += ch;
    }
  }
  msg += "'";
  return msg;
}

std::vector<antlr4::Token*> RdParserBase::deletedTokens() const {
  std::vector<size_t> indices(m_deleted.begin(), m_deleted.end());
  std::sort(indices.begin(), indices.end());
  std::vector<antlr4::Token*> tokens;
  tokens.reserve(indices.size());
  for (size_t i : indices) tokens.push_back(m_tokens->get(i));
  return tokens;
}

bool RdParserBase::recordSyntaxError() {
  antlr4::Token* t = failureToken();
  if (t == nullptr) return false;
  m_syntaxErrors.push_back(t);
  return true;
}

void RdParserBase::sortSyntaxErrors() {
  std::sort(m_syntaxErrors.begin(), m_syntaxErrors.end(),
            [](antlr4::Token* a, antlr4::Token* b) {
              return a->getTokenIndex() < b->getTokenIndex();
            });
  m_syntaxErrors.erase(
      std::unique(m_syntaxErrors.begin(), m_syntaxErrors.end()),
      m_syntaxErrors.end());
}

bool RdParserBase::cascadeFailure() const {
  if (m_resumeIndex == ~size_t{0} || failurePos() == ~size_t{0}) return false;
  // The position of the resume token in this parse's token list.
  const auto it = std::lower_bound(m_toks.begin(), m_toks.end(), m_resumeIndex,
                                   [](antlr4::Token* t, size_t index) {
                                     return t->getTokenIndex() < index;
                                   });
  const size_t resume = static_cast<size_t>(it - m_toks.begin());
  const size_t f = failurePos();
  if (f < resume || f - resume >= kCascadeTokens) return false;
  return !m_resumeClean || f == resume;
}

bool RdParserBase::deleteAroundFailure(bool cascade) {
  if (failurePos() == ~size_t{0} || m_toks.empty()) return false;
  const size_t eof = m_toks.size() - 1;  // the EOF token
  const size_t f = std::min(failurePos(), eof);
  auto in = [this](const std::vector<size_t>& types, size_t pos) {
    return std::find(types.begin(), types.end(), m_types[pos]) != types.end();
  };
  auto boundary = [&](size_t pos) {
    return in(m_stmtEnds, pos) || in(m_blockKeywords, pos);
  };
  size_t from = f;
  size_t to = f;
  // Whether a deletion ending at a statement end takes it.
  const bool takeEnd = !m_keepStmtEnds;
  if (cascade) {
    while (to != eof && !in(m_stmtEnds, to)) ++to;
    if (to != eof && takeEnd) ++to;
  } else {
    while (from > 0 && !boundary(from - 1)) --from;
    if (f != eof && !in(m_blockKeywords, f) &&
        (takeEnd || !in(m_stmtEnds, f))) {
      while (to != eof && !boundary(to)) ++to;
      if (to != eof && in(m_stmtEnds, to) && takeEnd) ++to;
    }
  }
  if (to == from) {
    if (f == eof) return false;
    to = f + 1;
  }
  for (size_t i = from; i < to; ++i)
    m_deleted.insert(m_toks[i]->getTokenIndex());
  m_resumeIndex = m_toks[to]->getTokenIndex();
  m_resumeClean =
      to > from && (takeEnd ? in(m_stmtEnds, to - 1) : in(m_stmtEnds, to));
  return true;
}

uint32_t RdParserBase::internDynSet(const uint64_t* words) {
  std::vector<uint64_t> key(words, words + m_words);
  auto it = m_sh->dynIds.find(key);
  if (it != m_sh->dynIds.end()) return it->second;
  const uint32_t id = static_cast<uint32_t>(m_sh->dynWords.size() / m_words);
  m_sh->dynWords.insert(m_sh->dynWords.end(), key.begin(), key.end());
  m_sh->dynIds.emplace(std::move(key), id);
  return id;
}

uint32_t RdParserBase::followOfCall(uint32_t site, uint32_t callerFollow) {
  const RdSite& s = m_sites[site];
  const uint64_t key =
      (uint64_t{site} << 32) | (s.reachesEnd ? callerFollow : 0xFFFFFFFFU);
  auto it = m_sh->callFollow.find(key);
  if (it != m_sh->callFollow.end()) return it->second;
  std::vector<uint64_t> words(m_setWords + s.follow * m_words,
                              m_setWords + (s.follow + 1) * m_words);
  if (s.reachesEnd) {
    for (size_t i = 0; i < m_words; ++i)
      words[i] |= m_sh->dynWords[callerFollow * m_words + i];
  }
  const uint32_t id = internDynSet(words.data());
  m_sh->callFollow.emplace(key, id);
  return id;
}

bool RdParserBase::fail() {
  // The furthest position any attempt failed at, speculative or not: where
  // the input stops making sense.
  if (m_failPos == ~size_t{0} || m_pos > m_failPos) m_failPos = m_pos;
  return false;
}

bool RdParserBase::match(size_t type, antlr4::ParserRuleContext* ctx) {
  if (m_abort || m_stop) return false;
  if (m_pos >= m_horizon) {
    m_stop = true;
    return false;
  }
  if (LA(1) != type) return fail();
  if (m_build) {
    auto* node = new antlr4::tree::TerminalNodeImpl(m_toks[m_pos]);
    own(node);
    ctx->addChild(node);
  }
  if (type == antlr4::Token::EOF) {
    if (m_build) m_matchedEOF = true;
  } else {
    ++m_pos;
    if (m_pos > m_consumedEnd) m_consumedEnd = m_pos;
  }
  return true;
}

bool RdParserBase::matchEofInSet(antlr4::ParserRuleContext* ctx) {
  const bool matched = m_matchedEOF;
  const bool ok = match(antlr4::Token::EOF, ctx);
  m_matchedEOF = matched;
  return ok;
}

bool RdParserBase::predFind(uint64_t key, int* result) const {
  auto it = m_sh->pred.find(key);
  if (it == m_sh->pred.end()) return false;
  const std::vector<PredEntry>& entries = it->second;
  const auto hit =
      std::find_if(entries.begin(), entries.end(), [this](const PredEntry& e) {
        return m_pos + e.len <= m_types.size() &&
               std::memcmp(&m_sh->predTypes[e.off], &m_types[m_pos],
                           e.len * sizeof(size_t)) == 0;
      });
  if (hit == entries.end()) return false;
  if (m_pos + hit->len - 1 > m_look) m_look = m_pos + hit->len - 1;
  *result = hit->result;
  return true;
}

void RdParserBase::predStore(uint64_t key, size_t len, int result) {
  std::vector<PredEntry>& v = m_sh->pred[key];
  if (v.size() >= 16) return;
  v.push_back(
      PredEntry{static_cast<uint32_t>(len), result, m_sh->predTypes.size()});
  m_sh->predTypes.insert(m_sh->predTypes.end(), m_types.begin() + m_pos,
                         m_types.begin() + m_pos + len);
}

bool RdParserBase::isTimeUnit() const {
  ++m_textPreds;
  const antlr4::Token* prev = prevTok();
  const antlr4::Token* cur = tokAt(m_pos);
  if (prev == nullptr || cur == nullptr) return false;
  return cur->getStartIndex() == prev->getStopIndex() + 1;
}

void RdParserBase::own(antlr4::tree::ParseTree* node) {
  m_arena.emplace_back(node);
}

void RdParserBase::replaceLastChild(antlr4::ParserRuleContext* parent,
                                    antlr4::ParserRuleContext* ctx) {
  if (parent == nullptr) {
    m_root = ctx;
    return;
  }
  parent->removeLastChild();
  parent->addChild(ctx);
}

antlr4::ParserRuleContext* RdParserBase::startRule(
    antlr4::ParserRuleContext* ctx, antlr4::ParserRuleContext* parent) {
  ctx->start = tokAt(m_pos);
  if (parent != nullptr) {
    parent->addChild(ctx);
  } else {
    m_root = ctx;
  }
  return ctx;
}

void RdParserBase::endRule(antlr4::ParserRuleContext* ctx) {
  ctx->stop = m_matchedEOF ? tokAt(m_pos) : prevTok();
}

antlr4::ParserRuleContext* RdParserBase::startRecursion(
    antlr4::ParserRuleContext* ctx) {
  ctx->start = tokAt(m_pos);
  return ctx;
}

antlr4::ParserRuleContext* RdParserBase::pushRecursion(
    antlr4::ParserRuleContext* prev, antlr4::ParserRuleContext* ctx) {
  prev->parent = ctx;
  prev->stop = prevTok();
  ctx->start = prev->start;
  ctx->addChild(prev);
  return ctx;
}

void RdParserBase::endRecursion(antlr4::ParserRuleContext* ctx,
                                antlr4::ParserRuleContext* parent) {
  ctx->stop = prevTok();
  ctx->parent = parent;
  if (parent != nullptr) {
    parent->addChild(ctx);
  } else {
    m_root = ctx;
  }
}

bool RdParserBase::stackExhausted() const {
  char probe = 0;
  return reinterpret_cast<uintptr_t>(&probe) < m_stackLow;
}

void RdParserBase::recordEscape(size_t index, const Escape& e) {
  for (EscapeRecorder* r : m_recorders) {
    if (r->index != index) continue;
    bool known = false;
    for (const Escape& k : r->escapes)
      known = known || (k.pos == e.pos && k.horizon == e.horizon);
    if (!known) r->escapes.push_back(e);
  }
}

int RdParserBase::continueCallers(int64_t site) {
  // An escape of each speculative frame on the way, from where it was
  // reached (what escape() of it answers): the same result, what it read
  // from there.  Not one call per frame: the frames that end together (the
  // closing of nested constructs) would nest as deep as the stack.
  struct Step {
    RuleFrame* rf;
    size_t index;
    size_t pos;
    size_t savedLow;
    size_t savedLook;
    uint64_t textPreds;
    uint64_t hits;
    uint64_t truncations;
  };
  std::vector<Frame> popped;
  std::vector<Step> steps;
  // Each escape evaluated runs decisions whose checks escape the frames
  // below: past a depth, the frames are popped as build-mode ones are,
  // which the stack would not hold for closing constructs nested as deep
  // as the input.
  const bool escapes = m_escDepth < kMaxEscapeDepth;
  ++m_escDepth;
  bool ok = site < 0 ||
            runSiteCont(static_cast<uint32_t>(site), m_frames.back().prec);
  int r = -1;
  while (ok && m_frames.back().site != kNoSite) {
    const Frame top = m_frames.back();
    if (top.owner != nullptr && escapes) {
      const size_t index = m_frames.size() - 1;
      if (index < m_escLow) m_escLow = index;
      bool known = false;
      for (const Escape& e : top.owner->m_escapes) {
        if (e.pos != m_pos || e.horizon != m_horizon) continue;
        mergeLook(e.look);
        if (e.hits) ++m_horizonHits;
        if (e.truncations) ++m_truncations;
        recordEscape(index, e);
        r = e.result;
        known = true;
        break;
      }
      if (known) break;
      steps.push_back(Step{top.owner, index, m_pos, m_lowWater, m_look,
                           m_textPreds, m_horizonHits, m_truncations});
      m_lowWater = ~size_t{0};
      m_look = m_pos;
      m_frames.pop_back();
      popped.push_back(top);
    } else {
      popped.push_back(popFrameForContinuation());
    }
    ok = runSiteCont(top.site, m_frames.back().prec);
  }
  --m_escDepth;
  if (r < 0) r = m_stop ? 2 : ok ? 1 : 0;
  m_stop = false;
  while (!popped.empty()) {
    m_frames.push_back(popped.back());
    popped.pop_back();
  }
  for (size_t i = steps.size(); i-- > 0;) {
    const Step& st = steps[i];
    const uint64_t look = uint64_t{m_look} |
                          (m_textPreds != st.textPreds ? uint64_t{1} << 63 : 0);
    if (st.savedLook > m_look) m_look = st.savedLook;
    // What it went down to is the invocation's escapes, asked again on a
    // hit: not a dependency of its own parse, but of its caller's.
    if (m_lowWater < st.rf->m_hiddenLow) st.rf->m_hiddenLow = m_lowWater;
    m_lowWater = st.savedLow;
    if (m_abort) continue;
    st.rf->m_escapes.push_back(
        Escape{st.pos, m_horizon, look, static_cast<int8_t>(r),
               m_horizonHits != st.hits, m_truncations != st.truncations});
    recordEscape(st.index, st.rf->m_escapes.back());
  }
  return m_abort ? 0 : r;
}

int RdParserBase::escape() {
  const size_t pos = m_pos;
  const int r = continueCallers(-1);
  m_pos = pos;
  return r;
}

int RdParserBase::askEscape(size_t pos, size_t horizon) {
  const size_t savedPos = m_pos;
  const size_t savedHorizon = m_horizon;
  m_pos = pos;
  m_horizon = horizon;
  const int r = escape();
  m_pos = savedPos;
  m_horizon = savedHorizon;
  return r;
}

int64_t RdParserBase::storeEscapes(const std::vector<Escape>& escapes) {
  m_escRanges.emplace_back(static_cast<uint32_t>(m_escTable.size()),
                           static_cast<uint32_t>(escapes.size()));
  m_escTable.insert(m_escTable.end(), escapes.begin(), escapes.end());
  return static_cast<int64_t>(m_escRanges.size() - 1);
}

bool RdParserBase::memoFindEscaped(const std::pair<uint64_t, uint64_t>& key,
                                   int64_t* value) {
  if (m_frames.back().owner == nullptr || m_escDepth >= kMaxReaskDepth)
    return false;
  for (uint64_t v = 0; v < kVariants; ++v) {
    const std::pair<uint64_t, uint64_t> vkey{key.first, key.second | (v << 41)};
    uint64_t look = 0;
    const int64_t* e = m_memo.find(vkey, &look);
    if (e == nullptr) return false;
    const int64_t found = *e;
    uint64_t clook = 0;
    const int64_t* c = m_memo.find(companionKey(vkey), &clook);
    if (c == nullptr) continue;
    // Copied: asking them parses, which may grow the table.
    const std::pair<uint32_t, uint32_t> range =
        m_escRanges[static_cast<size_t>(*c)];
    // What reached a horizon was the asking check's to take: the entry
    // says what the computation took.
    const uint64_t savedHits = m_horizonHits;
    const uint64_t savedTruncations = m_truncations;
    bool same = true;
    for (uint32_t i = 0; i < range.second && same; ++i) {
      const Escape esc = m_escTable[range.first + i];
      same = askEscape(esc.pos, std::min(esc.horizon, m_horizon)) == esc.result;
      if (m_abort) return false;
    }
    m_horizonHits = savedHits;
    m_truncations = savedTruncations;
    if (!same) continue;
    mergeLook(look);
    *value = found;
    return true;
  }
  return false;
}

void RdParserBase::memoStoreEscaped(const std::pair<uint64_t, uint64_t>& key,
                                    int64_t value, uint64_t look,
                                    const std::vector<Escape>& escapes) {
  for (uint64_t v = 0; v < kVariants; ++v) {
    const std::pair<uint64_t, uint64_t> vkey{key.first, key.second | (v << 41)};
    uint64_t vlook = 0;
    if (m_memo.find(vkey, &vlook) != nullptr) continue;
    m_memo.emplace(vkey, value, look);
    m_memo.emplace(companionKey(vkey), storeEscapes(escapes), 0);
    return;
  }
}

int RdParserBase::escapeAt(uint32_t site, size_t pos, size_t horizon) {
  // Asked again for each hit of an entry with escapes, the continuation of
  // the caller from `site` is, like escape(), a function of the caller's
  // invocation when it is speculative: kept on it, with the escapes of it
  // that the continuation asked, recorded again on a hit.  Else the hits
  // inside nested constructs would each parse again the continuations
  // around them.
  RuleFrame* const rf = m_frames.back().owner;
  const size_t index = m_frames.size() - 1;
  const bool keep = rf != nullptr && m_escDepth < kMaxEscapeDepth;
  if (keep) {
    for (const RuleFrame::SiteEscape& se : rf->m_siteEscapes) {
      if (se.site != site || se.escape.pos != pos ||
          se.escape.horizon != horizon)
        continue;
      mergeLook(se.escape.look);
      if (se.escape.hits) ++m_horizonHits;
      if (se.escape.truncations) ++m_truncations;
      if (index < m_escLow) m_escLow = index;
      for (const Escape& e : se.asked) recordEscape(index, e);
      return se.escape.result;
    }
  }
  const size_t savedPos = m_pos;
  const bool savedBuild = m_build;
  const size_t savedHorizon = m_horizon;
  const uint64_t savedHits = m_horizonHits;
  const uint64_t savedTruncations = m_truncations;
  m_build = false;
  m_pos = pos;
  m_horizon = horizon;
  EscapeRecorder rec{index, {}};
  if (keep) m_recorders.push_back(&rec);
  const LookMark lm = beginLook();
  const int r = continueCallers(site);
  const uint64_t look = regionLook(lm);
  endLook(lm);
  if (keep) {
    m_recorders.pop_back();
    if (!m_abort)
      rf->m_siteEscapes.push_back(RuleFrame::SiteEscape{
          site,
          Escape{pos, horizon, look, static_cast<int8_t>(r),
                 m_horizonHits != savedHits, m_truncations != savedTruncations},
          std::move(rec.escapes)});
  }
  m_pos = savedPos;
  m_build = savedBuild;
  m_horizon = savedHorizon;
  return r;
}

bool RdParserBase::escapesHold(int64_t index, uint32_t site,
                               std::vector<Answer>* answers) {
  if (m_escDepth >= kMaxReaskDepth) return false;
  // Copied: asking them parses, which may grow the table.
  const std::pair<uint32_t, uint32_t> range =
      m_escRanges[static_cast<size_t>(index)];
  for (uint32_t i = 0; i < range.second; ++i) {
    const Escape e = m_escTable[range.first + i];
    // Under the horizon of the check that asked, as a hit of an entry
    // without escapes takes what it said under the horizon it had.  What
    // reached a horizon was that check's to take: the entry says what its
    // parse took.
    const size_t horizon = std::min(e.horizon, m_horizon);
    int r = -1;
    for (const Answer& a : *answers) {
      if (a.pos == e.pos && a.horizon == horizon) r = a.result;
    }
    if (r < 0) {
      const uint64_t savedHits = m_horizonHits;
      const uint64_t savedTruncations = m_truncations;
      r = escapeAt(site, e.pos, horizon);
      m_horizonHits = savedHits;
      m_truncations = savedTruncations;
      if (m_abort) return false;
      answers->push_back(Answer{e.pos, horizon, r});
    }
    if (r != e.result) return false;
  }
  return true;
}

uint64_t RdParserBase::localContext(size_t k, uint32_t site, int prec,
                                    bool pending) const {
  // Frames top - k + 1 .. top; with `pending`, top is the frame about to be
  // pushed, (site, prec), and the others are the last k - 1 of the stack.
  const size_t n = m_frames.size() + (pending ? 1 : 0);
  const size_t first = n - k;  // index of the first frame of the region
  uint64_t h = 0x8CB92BA72F3D8DD7ULL;
  if (first > 0) {
    const Frame& below = m_frames[first - 1];
    h ^= (uint64_t{below.follow} << 1 | (below.site == kNoSite ? 1 : 0)) *
             0x9E3779B97F4A7C15ULL ^
         (uint64_t(below.prec & 0xff) * 0xC2B2AE3D27D4EB4FULL);
  }
  for (size_t i = first; i < n; ++i) {
    const bool own = pending && i == n - 1;
    const uint32_t s = own ? site : m_frames[i].site;
    const int p = own ? prec : m_frames[i].prec;
    h = (h ^ (uint64_t{s} * 0x9E3779B97F4A7C15ULL) ^
         (uint64_t(p & 0xff) << 56)) *
            0xBF58476D1CE4E5B9ULL +
        0x94D049BB133111EBULL;
  }
  return h ^ (uint64_t{k} * 0xD6E8FEB86659FD93ULL);
}

void RdParserBase::trimMemo() {
  // The build-mode parse never goes back: an entry for a position behind it
  // is never looked up again (but by a retry, which recomputes it).  Every
  // key holds its position in the low 40 bits of its second word.  Keeping
  // the table small keeps it in cache: a large file otherwise spends most
  // of its time missing in a table of a million entries.
  const uint64_t pos = m_pos;
  m_memo.filter([pos](const FlatMemo::Key& key, int64_t) {
    return (key.second & ((uint64_t{1} << 40) - 1)) >= pos;
  });
  // The escapes of the entries kept, in a new table.
  std::vector<Escape> table;
  std::vector<std::pair<uint32_t, uint32_t>> ranges;
  m_memo.transform([&](const FlatMemo::Key& key, int64_t v) {
    if (!isCompanion(key.second)) return v;
    const std::pair<uint32_t, uint32_t> r = m_escRanges[static_cast<size_t>(v)];
    ranges.emplace_back(static_cast<uint32_t>(table.size()), r.second);
    table.insert(table.end(), m_escTable.begin() + r.first,
                 m_escTable.begin() + r.first + r.second);
    return static_cast<int64_t>(ranges.size() - 1);
  });
  m_escTable.swap(table);
  m_escRanges.swap(ranges);
  if (m_memo.size() * 2 > m_memoLimit) m_memoLimit = m_memo.size() * 2;
}

RdParserBase::RuleFrame::RuleFrame(RdParserBase* parser, size_t rule, int prec,
                                   uint32_t site)
    : m_parser(parser), m_start(parser->m_pos) {
  if (parser->m_abort || parser->m_stop) {
    m_done = true;
    return;
  }
  const uint32_t follow =
      site == kNoSite
          ? 0
          : parser->followOfCall(site, parser->m_frames.back().follow);
  // The invocation's context: the call sites and precedences on the stack.
  const uint64_t ctx =
      (parser->m_frames.back().ctx ^ (uint64_t{site} * 0x9E3779B97F4A7C15ULL) ^
       (uint64_t(prec & 0xff) << 56)) *
          0xBF58476D1CE4E5B9ULL +
      0x94D049BB133111EBULL;
  m_ctx = ctx;
  if (parser->m_build && parser->m_memo.size() > parser->m_memoLimit)
    parser->trimMemo();
  if (!parser->m_build && ++parser->m_work > parser->m_budget) {
    parser->m_abort = true;
    parser->m_overBudget = true;
    m_done = true;
    return;
  }
  if (!parser->m_build) {
    m_key = (uint64_t{rule} << 40) | (uint64_t(prec & 0xff) << 32) | follow;
    m_key2 = m_start;
    // An entry is (end + 1, 0 for a failure) and, above bit 32, the lowest
    // stack size a continuation check inside reached: replayed on a hit, as
    // is a truncation by the horizon of an enclosing check.
    bool truncated = false;
    bool byContext = false;
    size_t localLow = ~size_t{0};  // the low water of a local-context hit
    uint64_t look = 0;
    // An entry with escapes holds when they say here what they said there
    // (asking them parses: the entry is copied first).
    int64_t found = 0;
    // The variants ask the same questions of the same context: answered
    // once.  Asking again would only repeat what the first asking did (what
    // it read, the escapes it recorded, the frames it went down to).
    std::vector<Answer> answers;
    auto holds = [&](const int64_t* v,
                     const std::pair<uint64_t, uint64_t>& key) {
      if (v == nullptr) return false;
      found = *v;
      if ((found & kEscapesBit) == 0) return true;
      uint64_t clook = 0;
      const int64_t* c = parser->m_memo.find(companionKey(key), &clook);
      return c != nullptr && parser->escapesHold(*c, site, &answers);
    };
    // The variants of a key: entries with escapes that said something else
    // in another context.
    auto variants = [&](const std::pair<uint64_t, uint64_t>& key) {
      for (uint64_t v = 0; v < kVariants; ++v) {
        const std::pair<uint64_t, uint64_t> vkey{key.first,
                                                 key.second | (v << 41)};
        const int64_t* e = parser->m_memo.find(vkey, &look);
        if (e == nullptr || parser->m_abort) return false;
        if (holds(e, vkey)) return true;
      }
      return false;
    };
    const int64_t* it = nullptr;
    if (variants({m_key, m_key2})) it = &found;
    if (parser->m_abort) {
      m_done = true;
      return;
    }
    if (it == nullptr) {
      // Entries that depended on the frames below this one: under the
      // context of as many frames as they reached (see localContext()).
      uint64_t mlook = 0;
      localLow = ~size_t{0};
      if (const int64_t* mask = parser->m_memo.find(
              {m_key, m_key2 | (uint64_t{1} << 58)}, &mlook)) {
        for (uint64_t bits = static_cast<uint64_t>(*mask);
             bits != 0 && it == nullptr; bits &= bits - 1) {
          const size_t k = lowestBit(bits);
          if (k > parser->m_frames.size() + 1) break;
          it = parser->m_memo.find(
              {parser->localContext(k, site, prec, true) ^ uint64_t{rule},
               m_start | (uint64_t{1} << 63) | (uint64_t{1} << 58)},
              &look);
          if (it != nullptr) {
            found = *it;
            localLow = parser->m_frames.size() + 1 - k;
          }
        }
      }
      if (it == nullptr) {
        const std::pair<uint64_t, uint64_t> key{ctx ^ uint64_t{rule},
                                                m_start | (uint64_t{1} << 63)};
        it = parser->m_memo.find(key, &look);
        if (!holds(it, key)) it = nullptr;
      }
      byContext = true;
    }
    if (it == nullptr && parser->m_horizon != ~size_t{0} && !parser->m_abort &&
        variants(truncatedKey())) {
      it = &found;
      truncated = true;
      byContext = true;
    }
    if (it == nullptr && parser->m_horizon != ~size_t{0} && !parser->m_abort) {
      const std::pair<uint64_t, uint64_t> key{
          ctx ^ uint64_t{rule} ^ (parser->m_horizon * 0xD6E8FEB86659FD93ULL),
          m_start | (uint64_t{3} << 62)};
      it = parser->m_memo.find(key, &look);
      if (!holds(it, key)) it = nullptr;
      truncated = it != nullptr;
      byContext = true;
    }
    if (parser->m_abort) {
      m_done = true;
      return;
    }
    if (it != nullptr) {
      m_done = true;
      parser->mergeLook(look);
      const uint64_t v = static_cast<uint64_t>(found);
      const uint64_t end1 = v & 0xffffffffULL;
      const size_t low = localLow != ~size_t{0}
                             ? localLow
                             : static_cast<size_t>((v >> 32) & 0x3fffffffULL);
      if (byContext && low < parser->m_lowWater) parser->m_lowWater = low;
      if (truncated) ++parser->m_truncations;
      if (v >> 63) ++parser->m_horizonHits;
      if (end1 != 0) {
        parser->m_pos = static_cast<size_t>(end1 - 1);
        m_result = true;
      }
      return;
    }
  }
  if (parser->stackExhausted()) {
    parser->m_abort = true;
    parser->m_tooDeep = true;
    m_done = true;
    return;
  }
  parser->m_frames.push_back(
      Frame{site, follow, prec, ctx,
            parser->m_build || !parser->m_escapesOn ? nullptr : this});
  m_pushed = true;
  m_savedEscLow = parser->m_escLow;
  parser->m_escLow = ~size_t{0};
  m_truncations = parser->m_truncations;
  m_hits = parser->m_horizonHits;
  m_index = parser->m_frames.size() - 1;
  m_savedLowWater = parser->m_lowWater;
  parser->m_lowWater = ~size_t{0};
  m_look = parser->beginLook();
}

RdParserBase::RuleFrame::~RuleFrame() {
  if (m_pushed) {
    m_parser->endLook(m_look);
    m_parser->m_frames.pop_back();
    if (m_savedLowWater < m_parser->m_lowWater)
      m_parser->m_lowWater = m_savedLowWater;
    if (m_savedEscLow < m_parser->m_escLow) m_parser->m_escLow = m_savedEscLow;
    if (m_hiddenLow < m_parser->m_lowWater) m_parser->m_lowWater = m_hiddenLow;
  }
}

bool RdParserBase::RuleFrame::finish(bool ok) {
  if (m_parser->m_abort || m_parser->m_stop) return false;
  // Memoised by (rule, position, precedence, follow set) -- all the parse
  // depends on -- with the escapes it was asked (the continuation checks
  // inside that went on past the end of this rule into its callers), in
  // one of kVariants entries.  When something else went below its frame
  // (a check that popped build-mode frames, an entry keyed by context), or
  // this runs inside a continuation check: by the frames it went down to,
  // or by (rule, position, context), the context being the whole invocation
  // stack.  When a check inside was cut short by an enclosing check's
  // horizon, the horizon is part of the key.
  if (!m_parser->m_build) {
    RdParserBase* const p = m_parser;
    const uint64_t low =
        p->m_lowWater < 0x3fffffffULL ? p->m_lowWater : 0x3fffffffULL;
    const bool escapes = !m_escapes.empty();
    const int64_t end =
        static_cast<int64_t>(
            (ok ? static_cast<uint64_t>(p->m_pos) + 1 : 0) | (low << 32) |
            (p->m_horizonHits != m_hits ? uint64_t{1} << 63 : 0)) |
        (escapes ? kEscapesBit : 0);
    const uint64_t rule = m_key >> 40;
    const uint64_t look = p->regionLook(m_look);
    // With escapes, the entry and its companion (the escapes to ask again).
    auto store = [&](const std::pair<uint64_t, uint64_t>& key) {
      p->m_memo.emplace(key, end, look);
      if (escapes)
        p->m_memo.emplace(companionKey(key), p->storeEscapes(m_escapes), 0);
    };
    // Under the rule's own key when nothing below its frame went into it
    // but through its escapes: in the first free variant.
    auto storeVariant = [&](const std::pair<uint64_t, uint64_t>& key) {
      for (uint64_t v = 0; v < kVariants; ++v) {
        const std::pair<uint64_t, uint64_t> vkey{key.first,
                                                 key.second | (v << 41)};
        uint64_t vlook = 0;
        if (p->m_memo.find(vkey, &vlook) == nullptr) {
          store(vkey);
          return true;
        }
      }
      return false;
    };
    const bool own = p->m_lowWater > m_index && p->m_checkDepth == 0;
    const bool truncated = p->m_truncations != m_truncations;
    // Without escapes (m_escapesOn off), a parse cut short is keyed by its
    // context and the horizon.
    if (own && (!truncated || p->m_escapesOn) &&
        storeVariant(truncated ? truncatedKey()
                               : std::make_pair(m_key, m_key2))) {
      // Stored under its own key.
    } else if (truncated) {
      store(
          std::make_pair(m_ctx ^ rule ^ (p->m_horizon * 0xD6E8FEB86659FD93ULL),
                         m_start | (uint64_t{3} << 62)));
    } else if (!escapes && p->m_lowWater <= m_index &&
               m_index + 1 - p->m_lowWater < 63) {
      // Under the context of the frames the computation went down to.
      const size_t k = m_index + 1 - m_parser->m_lowWater;
      m_parser->m_memo.emplace(
          std::make_pair(m_parser->localContext(k, 0, 0, false) ^ rule,
                         m_start | (uint64_t{1} << 63) | (uint64_t{1} << 58)),
          end, look);
      const std::pair<uint64_t, uint64_t> mkey{m_key,
                                               m_key2 | (uint64_t{1} << 58)};
      uint64_t mlook = 0;
      const int64_t* mask = m_parser->m_memo.find(mkey, &mlook);
      const int64_t bits = (mask ? *mask : 0) | (int64_t{1} << k);
      if (mask == nullptr)
        m_parser->m_memo.emplace(mkey, bits, 0);
      else
        const_cast<int64_t&>(*mask) = bits;
    } else {
      store(std::make_pair(m_ctx ^ rule, m_start | (uint64_t{1} << 63)));
    }
  }
  return ok;
}

}  // namespace SURELOG::rd
