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

/*
 * File:   RdParserBase.h
 *
 * Runtime of the generated recursive-descent parsers (SvRdParser,
 * VhdlRdParser).  They read the token stream of the ANTLR lexer and build
 * the parse tree the ANTLR-generated parser would build -- the same
 * `<Grammar>::<Rule>Context` classes, children, start/stop tokens and
 * parent links -- so every listener and tree walker runs unchanged.
 *
 * The parser only has to be right on VALID input: at the first syntax
 * error it gives up (parse() returns nullptr) and the caller re-parses the
 * file with ANTLR, which owns error messages and recovery.
 *
 * Hardening: no ANTLR prediction.  A decision is LL(1) or, when the
 * alternatives share a first token, a bounded speculation over the
 * candidates in order, with rule invocations memoised (packrat), so a parse
 * is linear in the input.  The recursion depth is bounded by the stack
 * actually available: past it the parse stops with tooDeep() set instead of
 * overflowing the stack.
 */

#ifndef SURELOG_RDPARSERBASE_H
#define SURELOG_RDPARSERBASE_H
#pragma once

#include <cstddef>
#include <cstdint>
#include <memory>
#include <functional>
#include <unordered_map>
#include <utility>
#include <vector>

namespace antlr4 {
class ParserRuleContext;
class Token;
class TokenStream;
namespace tree {
class ParseTree;
}
}  // namespace antlr4

namespace SURELOG::rd {

// What may follow a rule invocation inside the calling rule: a token set,
// and whether the rest of the calling rule can be empty (then whatever
// follows the caller may follow too).
struct RdSite {
  uint32_t follow;
  bool reachesEnd;
};

class RdParserBase {
 public:
  static constexpr uint32_t kNoSite = ~uint32_t{0};

  virtual ~RdParserBase();
  RdParserBase(const RdParserBase&) = delete;
  RdParserBase& operator=(const RdParserBase&) = delete;

  // The parse stopped because the input nests deeper than the stack allows.
  bool tooDeep() const { return m_tooDeep; }
  // The token where the (non-speculative) parse failed, or nullptr.
  antlr4::Token* failureToken() const;
  // Statistics: speculations run, memo entries.
  uint64_t speculations() const { return m_speculations; }
  uint64_t continuations() const { return m_continuations; }
  // Parses redone with a longer continuation horizon.
  uint64_t retries() const { return m_retries; }
  size_t memoSize() const { return m_memo.size(); }

  // Overrides the stack budget, in bytes (tests).
  void setStackBudget(size_t bytes) { m_stackBudgetOverride = bytes; }

 protected:
  RdParserBase(antlr4::TokenStream* tokens,
               const std::vector<std::vector<size_t>>& sets,
               const std::vector<RdSite>& sites, size_t tokenCapacity);

  // Resets the state; false if there are no tokens.
  bool beginParse();
  // Drops every token but the final EOF.
  void keepOnlyEof();

  // ---- tokens (on the default channel only)
  size_t LA(size_t k) const {
    const size_t i = m_pos + k - 1;
    return i < m_types.size() ? m_types[i] : m_types.back();
  }
  size_t typeAt(size_t pos) const {
    return pos < m_types.size() ? m_types[pos] : m_types.back();
  }
  antlr4::Token* tokAt(size_t pos) const {
    return pos < m_toks.size() ? m_toks[pos] : m_toks.back();
  }
  antlr4::Token* prevTok() const {
    return m_pos == 0 ? nullptr : m_toks[m_pos - 1];
  }

  // ---- token sets
  bool inSet(uint32_t set, size_t type) const {
    const size_t bit = type == kEofType ? 0 : type;
    if (bit >= m_capacity) return false;
    return (m_setWords[set * m_words + bit / 64] >> (bit % 64)) & 1U;
  }
  // Can `la` follow the current decision?  `localSet` is what follows it in
  // the rule; when the rest of the rule may be empty, what may follow this
  // invocation of the rule: the follow set of the real invocation stack
  // (exact LL(1) follow), speculating or not.
  bool followOk(size_t la, uint32_t localSet, bool reachesEnd) const {
    if (inSet(localSet, la)) return true;
    return reachesEnd && inDynSet(m_frames.back().follow, la);
  }

  // ---- matching
  bool match(size_t type, antlr4::ParserRuleContext* ctx);
  bool fail();
  bool isTimeUnit() const;

  // ---- tree building (build mode only)
  template <class Ctx>
  Ctx* newCtx(antlr4::ParserRuleContext* parent, uint32_t site) {
    Ctx* ctx = new Ctx(parent, site == kNoSite ? ~size_t{0} : size_t{site});
    own(ctx);
    return ctx;
  }
  template <class Label, class Base>
  Label* relabel(Base* base, antlr4::ParserRuleContext* parent) {
    Label* ctx = new Label(base);
    own(ctx);
    replaceLastChild(parent, ctx);
    return ctx;
  }
  antlr4::ParserRuleContext* startRule(antlr4::ParserRuleContext* ctx,
                                       antlr4::ParserRuleContext* parent);
  void endRule(antlr4::ParserRuleContext* ctx);
  antlr4::ParserRuleContext* startRecursion(antlr4::ParserRuleContext* ctx);
  antlr4::ParserRuleContext* pushRecursion(antlr4::ParserRuleContext* prev,
                                           antlr4::ParserRuleContext* ctx);
  void endRecursion(antlr4::ParserRuleContext* ctx,
                    antlr4::ParserRuleContext* parent);

  // One rule invocation: its follow set on the invocation stack, the memo
  // lookup while speculating (keyed by rule, position, precedence and that
  // follow set, which is all a rule's parse depends on), the stack check.
  class RuleFrame {
   public:
    RuleFrame(RdParserBase* parser, size_t rule, int prec, uint32_t site);
    ~RuleFrame();
    bool done() const { return m_done; }
    bool result() const { return m_result; }
    bool finish(bool ok);

   private:
    RdParserBase* const m_parser;
    uint64_t m_key = 0;
    uint64_t m_key2 = 0;
    size_t m_start = 0;
    bool m_done = false;
    bool m_result = false;
    bool m_pushed = false;
    uint64_t m_truncations = 0;
    size_t m_index = 0;
    size_t m_savedLowWater = 0;
    uint64_t m_ctx = 0;
  };

  static constexpr size_t kEofType = ~size_t{0};

  std::vector<antlr4::Token*> m_toks;
  std::vector<size_t> m_types;
  size_t m_pos = 0;
  bool m_build = true;
  bool m_abort = false;
  bool m_tooDeep = false;
  bool m_matchedEOF = false;
  uint64_t m_speculations = 0;
  size_t m_failPos = ~size_t{0};
  antlr4::ParserRuleContext* m_root = nullptr;
  // The rule invocations on the stack: call site, dynamic follow set (an
  // id into m_dynWords) and precedence.  The bottom one is the start rule's
  // (no site, the empty follow set).
  struct Frame {
    uint32_t site;
    uint32_t follow;
    int prec;
    uint64_t ctx;  // hash of the sites and precedences of the stack
  };
  std::vector<Frame> m_frames;
  // While checking a continuation: the token index where the check stops
  // with success (match() throws HorizonReached there).
  struct HorizonReached {};
  size_t m_horizon = ~size_t{0};
  size_t m_horizonTokens = 32;
  uint64_t m_continuations = 0;
  uint64_t m_retries = 0;
  uint64_t m_horizonHits = 0;  // continuation checks that reached the horizon
  // Continuation checks cut short by an enclosing check's horizon.
  uint64_t m_truncations = 0;
  // The lowest stack size a continuation check popped down to, since the
  // innermost rule invocation started.
  size_t m_lowWater = ~size_t{0};
  Frame popFrameForContinuation();
  // SURELOG_RDPARSER_TRACE: logs the continuation checks to stderr.
  bool m_trace = false;
  void trace(size_t pos, int nv, const int* viable, const size_t* ends, int k,
             bool ok) const;

  // The memo table, for the continuation checks of the generated parser.
  bool memoFind(const std::pair<uint64_t, uint64_t>& key, int64_t* value) const {
    auto it = m_memo.find(key);
    if (it == m_memo.end()) return false;
    *value = it->second;
    return true;
  }
  void memoStore(const std::pair<uint64_t, uint64_t>& key, int64_t value) {
    m_memo.emplace(key, value);
  }

 private:
  void own(antlr4::tree::ParseTree* node);
  void replaceLastChild(antlr4::ParserRuleContext* parent,
                        antlr4::ParserRuleContext* ctx);
  bool stackExhausted() const;
  bool inDynSet(uint32_t id, size_t type) const {
    const size_t bit = type == kEofType ? 0 : type;
    if (bit >= m_capacity) return false;
    return (m_dynWords[id * m_words + bit / 64] >> (bit % 64)) & 1U;
  }
  // The follow set of an invocation at `site` from a caller whose follow
  // set is `callerFollow`.
  uint32_t followOfCall(uint32_t site, uint32_t callerFollow);
  uint32_t internDynSet(const uint64_t* words);

  struct MemoKeyHash {
    size_t operator()(const std::pair<uint64_t, uint64_t>& k) const {
      return std::hash<uint64_t>()(k.first * 0x9E3779B97F4A7C15ULL ^ k.second);
    }
  };
  struct SetKeyHash {
    size_t operator()(const std::vector<uint64_t>& k) const {
      uint64_t h = 1469598103934665603ULL;
      for (uint64_t w : k) h = (h ^ w) * 1099511628211ULL;
      return static_cast<size_t>(h);
    }
  };

  antlr4::TokenStream* const m_tokens;
  const std::vector<RdSite>& m_sites;
  const size_t m_capacity;
  const size_t m_words;
  std::vector<uint64_t> m_setWords;
  std::unordered_map<std::pair<uint64_t, uint64_t>, int64_t, MemoKeyHash>
      m_memo;
  std::vector<uint64_t> m_dynWords;  // dynamic follow sets, m_words each
  std::unordered_map<std::vector<uint64_t>, uint32_t, SetKeyHash> m_dynIds;
  std::unordered_map<uint64_t, uint32_t> m_callFollow;  // (site, caller)
  std::vector<std::unique_ptr<antlr4::tree::ParseTree>> m_arena;
  uintptr_t m_stackLow = 0;  // lowest usable stack address
  size_t m_stackBudgetOverride = 0;
};

}  // namespace SURELOG::rd

#endif  // SURELOG_RDPARSERBASE_H
