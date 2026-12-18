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
 * File:   SourceStore.cpp
 */

#include "Surelog/SourceCompile/SourceStore.h"

#include <antlr4-runtime.h>
#include <parser/SV3_1aPpParser.h>
#include <parser/VhdlParser.h>
#include <uhdm/BaseClass.h>
#include <uhdm/UhdmListener.h>
#include <uhdm/uhdm.h>
#include <uhdm/uhdm_vpi_user.h>

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "Surelog/CommandLine/CommandLineParser.h"
#include "Surelog/Common/FileSystem.h"
#include "Surelog/Design/Design.h"
#include "Surelog/Design/FileContent.h"
#include "Surelog/SourceCompile/SymbolTable.h"
#include "Surelog/SourceCompile/VObjectTypes.h"

namespace SURELOG {

namespace {

bool validUtf8(std::string_view s) {
  size_t i = 0;
  while (i < s.size()) {
    const unsigned char c = static_cast<unsigned char>(s[i]);
    size_t n;
    if (c < 0x80)
      n = 0;
    else if ((c >> 5) == 6)
      n = 1;
    else if ((c >> 4) == 14)
      n = 2;
    else if ((c >> 3) == 30)
      n = 3;
    else
      return false;
    for (size_t k = 1; k <= n; ++k) {
      if (i + k >= s.size()) return false;
      if ((static_cast<unsigned char>(s[i + k]) >> 6) != 2) return false;
    }
    i += n + 1;
  }
  return true;
}

// The length of the UTF-8 sequence that starts with `c` (1 for a stray byte).
size_t utf8Len(unsigned char c) {
  if (c < 0x80) return 1;
  if ((c >> 5) == 6) return 2;
  if ((c >> 4) == 14) return 3;
  if ((c >> 3) == 30) return 4;
  return 1;
}

std::string fnv1a64(std::string_view s) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (const char c : s) {
    h ^= static_cast<unsigned char>(c);
    h *= 0x100000001b3ULL;
  }
  char buf[32];
  std::snprintf(buf, sizeof(buf), "fnv1a64:%016llx",
                static_cast<unsigned long long>(h));
  return buf;
}

std::string trim(std::string_view s) {
  size_t b = 0;
  size_t e = s.size();
  while (b < e && isspace(static_cast<unsigned char>(s[b]))) ++b;
  while (e > b && isspace(static_cast<unsigned char>(s[e - 1]))) --e;
  return std::string(s.substr(b, e - b));
}

}  // namespace

// ------------------------------------------------------------------ files

int32_t SourceStore::addFile(PathId id, Language language,
                             std::string_view library) {
  {
    std::lock_guard<std::mutex> lock(m_mutex);
    if (int32_t i = fileIndexLocked(id); i >= 0) return i;
  }
  std::string bytes;
  if (!FileSystem::getInstance()->readContent(id, bytes)) return -1;
  return addFile(id, language, library, bytes);
}

int32_t SourceStore::addFile(PathId id, Language language,
                             std::string_view library, std::string_view bytes) {
  std::lock_guard<std::mutex> lock(m_mutex);
  return addFileLocked(id, language, library, bytes);
}

int32_t SourceStore::fileIndexLocked(PathId id) const {
  auto it = m_index.find(id);
  return it == m_index.end() ? -1 : it->second;
}

int32_t SourceStore::addFileLocked(PathId id, Language language,
                                   std::string_view library,
                                   std::string_view bytes) {
  if (int32_t i = fileIndexLocked(id); i >= 0) return i;
  File f;
  f.id = id;
  f.bytes.assign(bytes.data(), bytes.size());
  f.language = language;
  f.library = library;
  f.order = static_cast<uint32_t>(m_files.size());
  f.utf8 = validUtf8(f.bytes);
  if (f.bytes.size() >= 3 && f.bytes.compare(0, 3, "\xEF\xBB\xBF") == 0)
    f.encoding = vpiEncodingUtf8Bom;
  else if (f.utf8)
    f.encoding = vpiEncodingUtf8;
  else
    f.encoding = vpiEncodingLatin1;
  f.lineStarts.push_back(0);
  for (uint32_t i = 0; i < f.bytes.size(); ++i) {
    if (f.bytes[i] == '\n') f.lineStarts.push_back(i + 1);
    if (f.bytes[i] != '\r') f.ppMap.push_back(i);
  }
  f.ppMap.push_back(static_cast<uint32_t>(f.bytes.size()));
  const int32_t index = static_cast<int32_t>(m_files.size());
  m_files.push_back(std::move(f));
  m_index.emplace(id, index);
  return index;
}

uint32_t SourceStore::ppOffset(int32_t file, size_t index) const {
  std::lock_guard<std::mutex> lock(m_mutex);
  if (file < 0 || file >= static_cast<int32_t>(m_files.size())) return 0;
  const std::vector<uint32_t>& map = m_files[file].ppMap;
  return map[std::min(index, map.size() - 1)];
}

void SourceStore::indexExpansionsLocked() {
  for (File& f : m_files) f.lineExpansions.clear();
  std::set<std::pair<int32_t, uint32_t>> seen;
  for (const Occurrence& o : m_occurrences) {
    if (o.kind != vpiSrcMacroExpansion || o.file < 0 || o.expandedLength < 0)
      continue;
    if (!seen.emplace(o.file, o.start).second) continue;
    File& f = m_files[o.file];
    auto it =
        std::upper_bound(f.lineStarts.begin(), f.lineStarts.end(), o.start);
    const uint32_t line = static_cast<uint32_t>(it - f.lineStarts.begin());
    // On one line.
    if (it != f.lineStarts.end() && o.end > *it) continue;
    f.lineExpansions[line].push_back(
        {o.start, o.end, static_cast<uint32_t>(o.expandedLength)});
  }
  for (const Adjustment& a : m_adjustments) {
    if (a.file < 0 || a.file >= static_cast<int32_t>(m_files.size())) continue;
    File& f = m_files[a.file];
    auto it = std::upper_bound(f.lineStarts.begin(), f.lineStarts.end(),
                               a.expansion.start);
    const uint32_t line = static_cast<uint32_t>(it - f.lineStarts.begin());
    f.lineExpansions[line].push_back(a.expansion);
  }
  for (File& f : m_files)
    for (auto& [line, v] : f.lineExpansions)
      std::sort(v.begin(), v.end(), [](const Expansion& a, const Expansion& b) {
        return a.start < b.start;
      });
}

uint32_t SourceStore::offsetLocked(const File& f, uint32_t line,
                                   uint32_t column, bool isEnd) const {
  if (line == 0) return 0;
  if (line > f.lineStarts.size()) return static_cast<uint32_t>(f.bytes.size());
  uint32_t pos = f.lineStarts[line - 1];
  // The VHDL lexer does not see a byte order mark: it is in no column.
  if (line == 1 && f.language == Language::VHDL &&
      f.encoding == vpiEncodingUtf8Bom)
    pos = 3;
  const uint32_t lineEnd = line < f.lineStarts.size()
                               ? f.lineStarts[line] - 1
                               : static_cast<uint32_t>(f.bytes.size());
  const bool codePoints = f.language == Language::VHDL && f.utf8;
  const std::vector<Expansion>* expansions = nullptr;
  if (auto it = f.lineExpansions.find(line); it != f.lineExpansions.end())
    expansions = &it->second;
  size_t next = 0;
  for (uint32_t c = 1; c < column && pos < lineEnd;) {
    if (expansions != nullptr) {
      while (next < expansions->size() && (*expansions)[next].start < pos)
        ++next;
      if (next < expansions->size() && (*expansions)[next].start == pos) {
        const Expansion& e = (*expansions)[next++];
        if (column - c < e.length) return isEnd ? e.end : e.start;
        c += e.length;
        pos = e.end;
        continue;
      }
    }
    const unsigned char b = static_cast<unsigned char>(f.bytes[pos]);
    if (f.language != Language::VHDL && b == '\r') {
      ++pos;  // not seen by the preprocessor
      continue;
    }
    pos += codePoints ? static_cast<uint32_t>(utf8Len(b)) : 1;
    ++c;
  }
  // A start does not begin on bytes that take no column (the white space
  // that ends an escaped identifier).
  if (!isEnd && expansions != nullptr) {
    for (const Expansion& e : *expansions)
      if (e.start == pos && e.length == 0) pos = e.end;
  }
  return std::min(pos, lineEnd);
}

void SourceStore::trimSpan(int32_t file, uint32_t& start, uint32_t& end) const {
  std::lock_guard<std::mutex> lock(m_mutex);
  if (file < 0 || file >= static_cast<int32_t>(m_files.size())) return;
  const std::string& b = m_files[file].bytes;
  end = std::min<uint32_t>(end, static_cast<uint32_t>(b.size()));
  while (start < end && isspace(static_cast<unsigned char>(b[start]))) ++start;
  while (end > start && isspace(static_cast<unsigned char>(b[end - 1]))) --end;
}

void SourceStore::addColumnAdjustment(int32_t file, uint32_t start,
                                      uint32_t end, uint32_t length) {
  std::lock_guard<std::mutex> lock(m_mutex);
  m_adjustments.push_back({file, {start, end, length}});
}

int32_t SourceStore::addOccurrence(const Occurrence& o) {
  std::lock_guard<std::mutex> lock(m_mutex);
  m_occurrences.push_back(o);
  return static_cast<int32_t>(m_occurrences.size() - 1);
}

void SourceStore::addRegions(int32_t file, std::vector<Region>&& regions) {
  std::lock_guard<std::mutex> lock(m_mutex);
  if (file < 0 || file >= static_cast<int32_t>(m_files.size())) return;
  std::vector<Region>& to = m_files[file].regions;
  for (Region& r : regions) to.push_back(std::move(r));
}

uint32_t SourceStore::newGroup() {
  std::lock_guard<std::mutex> lock(m_mutex);
  return ++m_groups;
}

// ------------------------------------------------- SV preprocessor passes

void SourcePpPass::span(antlr4::ParserRuleContext* ctx, uint32_t& start,
                        uint32_t& end) const {
  start = end = 0;
  if (ctx == nullptr || ctx->getStart() == nullptr) return;
  start = m_store->ppOffset(m_file, ctx->getStart()->getStartIndex());
  const antlr4::Token* stop = ctx->getStop();
  if (stop == nullptr || stop->getStopIndex() == INVALID_INDEX ||
      stop->getStopIndex() < ctx->getStart()->getStartIndex()) {
    end = start;
    return;
  }
  // The offset after the last character (a CR before it is not part of
  // the token).
  end = m_store->ppOffset(m_file, stop->getStopIndex()) + 1;
}

void SourcePpPass::conditional(Cond what, antlr4::ParserRuleContext* ctx,
                               bool activeAfter) {
  uint32_t start, end;
  span(ctx, start, end);
  std::string text = ctx->getText();
  std::string keyword;
  size_t p = text.find_first_of(" \t\n", 1);
  keyword = trim(text.substr(1, p == std::string::npos ? p : p - 1));
  // `endif // comment: the comment is not part of the directive.
  std::string predicate =
      p == std::string::npos ? std::string() : trim(text.substr(p));
  if (keyword == "else" || keyword == "endif") predicate.clear();
  if (what == Cond::Open) {
    m_open.push_back({m_store->newGroup(), {}});
  } else if (m_open.empty()) {
    return;  // unbalanced: reported by the preprocessor
  }
  Group& g = m_open.back();
  g.arms.push_back(
      {start, end, what == Cond::Close || activeAfter, keyword, predicate});
  if (what != Cond::Close) return;
  // The group is complete: its directives, and the text of every arm not
  // read.
  for (size_t i = 0; i < g.arms.size(); ++i) {
    const Arm& a = g.arms[i];
    SourceStore::Region r;
    r.kind = vpiSrcCondDirective;
    r.name = a.keyword;
    r.start = a.start;
    r.end = a.end;
    r.predicate = a.predicate;
    r.selected = a.selected;
    r.group = g.id;
    r.occurrence = m_occurrence;
    m_regions.push_back(r);
    if (i + 1 < g.arms.size() && !a.selected && g.arms[i + 1].start > a.end) {
      SourceStore::Region in;
      in.kind = vpiSrcInactive;
      in.start = a.end;
      in.end = g.arms[i + 1].start;
      in.group = g.id;
      in.occurrence = m_occurrence;
      m_regions.push_back(in);
    }
  }
  m_open.pop_back();
}

void SourcePpPass::expansion(antlr4::ParserRuleContext* ctx,
                             std::string_view text) {
  uint32_t start, end;
  span(ctx, start, end);
  m_expanded[start] = text.find('\n') == std::string_view::npos
                          ? static_cast<int64_t>(text.size())
                          : -1;
}

void SourcePpPass::escaped(antlr4::ParserRuleContext* ctx, size_t appended) {
  uint32_t start, end;
  span(ctx, start, end);
  if (end <= start) return;
  // `\name` takes the rewritten columns; the white space that ends it is
  // consumed (no column), unless it is a newline, which is kept.
  const std::string text = ctx->getText();
  uint32_t nameEnd = end;
  if (!text.empty() && (text.back() == ' ' || text.back() == '\t'))
    nameEnd = end - 1;
  else if (!text.empty() && (text.back() == '\n' || text.back() == '\r'))
    nameEnd = end - 1;
  m_store->addColumnAdjustment(m_file, start, nameEnd,
                               static_cast<uint32_t>(appended));
  if (nameEnd < end && text.back() != '\n' && text.back() != '\r')
    m_store->addColumnAdjustment(m_file, nameEnd, end, 0);
}

void SourcePpPass::translate(antlr4::ParserRuleContext* ctx, bool off) {
  uint32_t start, end;
  span(ctx, start, end);
  if (off) {
    if (m_translateOff < 0) m_translateOff = end;
    return;
  }
  if (m_translateOff < 0) return;
  SourceStore::Region r;
  r.kind = vpiSrcFiltered;
  r.name = "translate_off";
  r.start = static_cast<uint32_t>(m_translateOff);
  r.end = start;
  m_translateOff = -1;
  m_store->trimSpan(m_file, r.start, r.end);
  if (r.start < r.end) m_regions.push_back(r);
}

int32_t SourcePpPass::include(antlr4::ParserRuleContext* ctx,
                              std::string_view name, PathId target) {
  SourceStore::Occurrence o;
  o.kind = vpiSrcInclude;
  o.name = name;
  o.file = m_file;
  span(ctx, o.start, o.end);
  o.target = target;
  o.parent = m_occurrence;
  return m_store->addOccurrence(o);
}

bool SourcePpPass::inactive(uint32_t offset) const {
  return std::any_of(m_regions.begin(), m_regions.end(),
                     [offset](const SourceStore::Region& r) {
                       return r.kind == vpiSrcInactive && r.start <= offset &&
                              offset < r.end;
                     });
}

void SourcePpPass::macroInstance(antlr4::ParserRuleContext* ctx, int32_t parent,
                                 bool outermost) {
  SourceStore::Occurrence o;
  o.kind = vpiSrcMacroExpansion;
  o.file = m_file;
  span(ctx, o.start, o.end);
  o.parent = parent;
  // Only the outermost call's text is replaced by its expansion; a call in
  // its arguments is expanded inside it.
  if (auto it = m_expanded.find(o.start); outermost && it != m_expanded.end())
    o.expandedLength = it->second;
  if (!ctx->children.empty()) {
    o.name = trim(ctx->children.front()->getText());
    if (!o.name.empty() && o.name[0] == '`') o.name.erase(0, 1);
    if (!o.name.empty() && o.name[0] == '\\') o.name.erase(0, 1);
  }
  const int32_t self = m_store->addOccurrence(o);
  // The calls written in the arguments, nested in this one.
  std::vector<antlr4::tree::ParseTree*> stack(ctx->children.rbegin(),
                                              ctx->children.rend());
  while (!stack.empty()) {
    auto* c = dynamic_cast<antlr4::ParserRuleContext*>(stack.back());
    stack.pop_back();
    if (c == nullptr) continue;
    if (c->getRuleIndex() == SV3_1aPpParser::RuleMacro_instance) {
      macroInstance(c, self, false);
      continue;
    }
    stack.insert(stack.end(), c->children.rbegin(), c->children.rend());
  }
}

void SourcePpPass::walk(antlr4::tree::ParseTree* t,
                        const std::vector<std::string>& ruleNames) {
  auto* ctx = dynamic_cast<antlr4::ParserRuleContext*>(t);
  if (ctx == nullptr) return;
  const size_t rule = ctx->getRuleIndex();
  const std::string_view name =
      rule < ruleNames.size() ? std::string_view(ruleNames[rule]) : "";
  if (rule == SV3_1aPpParser::RuleMacro_definition) {
    SourceStore::Region r;
    r.kind = vpiSrcMacroDefinition;
    span(ctx, r.start, r.end);
    // The macro's name: the identifier after `define.
    if (!ctx->children.empty()) {
      if (auto* def =
              dynamic_cast<antlr4::ParserRuleContext*>(ctx->children.front())) {
        for (antlr4::tree::ParseTree* c : def->children) {
          auto* term = dynamic_cast<antlr4::tree::TerminalNode*>(c);
          if (term == nullptr) continue;
          const size_t type = term->getSymbol()->getType();
          if (type == SV3_1aPpParser::Simple_identifier ||
              type == SV3_1aPpParser::ESCAPED_IDENTIFIER) {
            r.name = trim(term->getText());
            if (!r.name.empty() && r.name[0] == '\\') r.name.erase(0, 1);
            break;
          }
        }
      }
    }
    r.selected = !inactive(r.start);
    r.occurrence = m_occurrence;
    m_regions.push_back(r);
    return;  // nothing inside a definition is read here
  }
  if (rule == SV3_1aPpParser::RuleMacro_instance) {
    uint32_t start, end;
    span(ctx, start, end);
    if (!inactive(start)) macroInstance(ctx, m_occurrence, true);
    return;  // a macro in the arguments is part of this expansion
  }
  const bool conditional = rule == SV3_1aPpParser::RuleIfdef_directive ||
                           rule == SV3_1aPpParser::RuleIfndef_directive ||
                           rule == SV3_1aPpParser::RuleElsif_directive ||
                           rule == SV3_1aPpParser::RuleElse_directive ||
                           rule == SV3_1aPpParser::RuleEndif_directive;
  constexpr std::string_view kSuffix = "_directive";
  if (!conditional && name.size() > kSuffix.size() &&
      name.substr(name.size() - kSuffix.size()) == kSuffix) {
    SourceStore::Region r;
    r.kind = vpiSrcDirective;
    r.name = name.substr(0, name.size() - kSuffix.size());
    span(ctx, r.start, r.end);
    r.selected = !inactive(r.start);
    r.occurrence = m_occurrence;
    m_regions.push_back(r);
    return;
  }
  for (antlr4::tree::ParseTree* c : ctx->children) walk(c, ruleNames);
}

void SourcePpPass::finish(antlr4::tree::ParseTree* tree,
                          const std::vector<std::string>& ruleNames) {
  if (tree != nullptr) walk(tree, ruleNames);
  m_store->addRegions(m_file, std::move(m_regions));
  m_regions.clear();
}

// ---------------------------------------------------------------- VHDL

namespace {

int32_t vhdlKind(size_t rule) {
  switch (rule) {
    case VhdlParser::RuleEntity_declaration:
      return vpiSrcVhdlEntity;
    case VhdlParser::RuleArchitecture_body:
      return vpiSrcVhdlArchitecture;
    case VhdlParser::RulePackage_declaration:
      return vpiSrcVhdlPackage;
    case VhdlParser::RulePackage_body:
      return vpiSrcVhdlPackageBody;
    case VhdlParser::RuleConfiguration_declaration:
      return vpiSrcVhdlConfiguration;
    case VhdlParser::RuleContext_declaration:
      return vpiSrcVhdlContext;
    case VhdlParser::RuleLibrary_clause:
      return vpiSrcVhdlLibraryClause;
    case VhdlParser::RuleUse_clause:
      return vpiSrcVhdlUseClause;
    case VhdlParser::RuleContext_reference:
      return vpiSrcVhdlContextRef;
    case VhdlParser::RuleComponent_declaration:
      return vpiSrcVhdlComponent;
    case VhdlParser::RuleComponent_instantiation_statement:
      return vpiSrcVhdlInstance;
    case VhdlParser::RuleGeneric_map_aspect:
      return vpiSrcVhdlGenericMap;
    case VhdlParser::RulePort_map_aspect:
      return vpiSrcVhdlPortMap;
    case VhdlParser::RuleAssociation_element:
      return vpiSrcVhdlPositionalAssoc;  // named: decided by the caller
    case VhdlParser::RuleFormal_part:
      return vpiSrcFormal;
    case VhdlParser::RuleActual_part:
      return vpiSrcActual;
    case VhdlParser::RuleSignal_declaration:
      return vpiSrcVhdlSignalDecl;
    case VhdlParser::RuleConstant_declaration:
      return vpiSrcVhdlConstantDecl;
    case VhdlParser::RuleVariable_declaration:
      return vpiSrcVhdlVariableDecl;
    case VhdlParser::RuleType_declaration:
    case VhdlParser::RuleSubtype_declaration:
      return vpiSrcVhdlTypeDecl;
    case VhdlParser::RuleProcess_statement:
      return vpiSrcVhdlProcess;
    case VhdlParser::RuleConcurrent_signal_assignment_statement:
      return vpiSrcVhdlConcurrentAssign;
    case VhdlParser::RuleGenerate_statement:
      return vpiSrcVhdlGenerate;
    case VhdlParser::RuleBlock_statement:
      return vpiSrcVhdlBlock;
    case VhdlParser::RuleSubprogram_body:
    case VhdlParser::RuleSubprogram_declaration:
      return vpiSrcVhdlSubprogram;
    case VhdlParser::RuleExplicit_range:
      return vpiSrcVhdlRange;
    case VhdlParser::RuleConfiguration_specification:
    case VhdlParser::RuleComponent_configuration:
      return vpiSrcVhdlConfigSpec;
    case VhdlParser::RuleInterface_element:
      return vpiSrcVhdlPortDecl;  // generic: decided by the caller
    default:
      return 0;
  }
}

// The first identifier under `t`.
antlr4::ParserRuleContext* firstIdentifier(antlr4::tree::ParseTree* t,
                                           int depth = 6) {
  auto* ctx = dynamic_cast<antlr4::ParserRuleContext*>(t);
  if (ctx == nullptr || depth == 0) return nullptr;
  if (ctx->getRuleIndex() == VhdlParser::RuleIdentifier) return ctx;
  for (antlr4::tree::ParseTree* c : ctx->children)
    if (antlr4::ParserRuleContext* n = firstIdentifier(c, depth - 1)) return n;
  return nullptr;
}

antlr4::ParserRuleContext* childRule(antlr4::ParserRuleContext* ctx,
                                     size_t rule) {
  for (antlr4::tree::ParseTree* c : ctx->children)
    if (auto* r = dynamic_cast<antlr4::ParserRuleContext*>(c))
      if (r->getRuleIndex() == rule) return r;
  return nullptr;
}

// Whether an association element is one of a generic or port map's.
bool inMapAspect(antlr4::tree::ParseTree* element) {
  if (element == nullptr || element->parent == nullptr) return false;
  auto* aspect =
      dynamic_cast<antlr4::ParserRuleContext*>(element->parent->parent);
  return aspect != nullptr &&
         (aspect->getRuleIndex() == VhdlParser::RuleGeneric_map_aspect ||
          aspect->getRuleIndex() == VhdlParser::RulePort_map_aspect);
}

struct VhdlWalker {
  std::vector<uint32_t> cpToByte;  // code point index -> file offset
  std::vector<SourceStore::Node>* nodes;
  const std::string* bytes;

  uint32_t at(size_t cp) const {
    return cpToByte[std::min(cp, cpToByte.size() - 1)];
  }

  // The identifier is a label: a `:` (not `:=`) follows it.
  bool labels(antlr4::ParserRuleContext* id) const {
    if (id->getStop() == nullptr) return false;
    const std::string_view b(*bytes);
    size_t p = at(id->getStop()->getStopIndex() + 1);
    while (p < b.size() && isspace(static_cast<unsigned char>(b[p]))) ++p;
    return p < b.size() && b[p] == ':' &&
           (p + 1 >= b.size() || b[p + 1] != '=');
  }

  void walk(antlr4::tree::ParseTree* t) {
    auto* ctx = dynamic_cast<antlr4::ParserRuleContext*>(t);
    if (ctx == nullptr) return;
    const size_t rule = ctx->getRuleIndex();
    // Every identifier as written, a reference's as much as a
    // declaration's: what a rename edits.
    if (rule == VhdlParser::RuleIdentifier && ctx->getStart() != nullptr &&
        ctx->getStop() != nullptr &&
        ctx->getStop()->getStopIndex() != INVALID_INDEX) {
      SourceStore::Node nn;
      nn.kind = vpiSrcReference;  // a declaration's own is its name node
      nn.name = ctx->getText();
      nn.start = at(ctx->getStart()->getStartIndex());
      nn.end = at(ctx->getStop()->getStopIndex() + 1);
      if (nn.start < nn.end) nodes->push_back(std::move(nn));
      return;
    }
    int32_t kind = vhdlKind(rule);
    if (kind != 0 && ctx->getStart() != nullptr) {
      antlr4::ParserRuleContext* spanCtx = ctx;
      antlr4::ParserRuleContext* nameCtx = nullptr;
      std::string name;
      // A labelled statement: the label is part of it.
      if (auto* parent =
              dynamic_cast<antlr4::ParserRuleContext*>(ctx->parent)) {
        antlr4::ParserRuleContext* p = parent;
        if (p->getRuleIndex() ==
                VhdlParser::RuleConcurrent_statement_with_optional_label &&
            p->parent != nullptr)
          p = dynamic_cast<antlr4::ParserRuleContext*>(p->parent);
        if (p != nullptr &&
            p->getRuleIndex() == VhdlParser::RuleConcurrent_statement) {
          if (antlr4::ParserRuleContext* label =
                  childRule(p, VhdlParser::RuleLabel)) {
            spanCtx = p;
            nameCtx = label;
            name = label->getText();
          }
        }
      }
      if ((rule == VhdlParser::RuleAssociation_element ||
           rule == VhdlParser::RuleFormal_part ||
           rule == VhdlParser::RuleActual_part) &&
          !inMapAspect(rule == VhdlParser::RuleAssociation_element
                           ? ctx
                           : ctx->parent)) {
        // A function call or an indexed name, not a map's association.
        kind = 0;
      } else if (rule == VhdlParser::RuleAssociation_element) {
        antlr4::ParserRuleContext* formal =
            childRule(ctx, VhdlParser::RuleFormal_part);
        if (formal != nullptr) {
          kind = vpiSrcVhdlNamedAssoc;
          name = formal->getText();
        }
      } else if (rule == VhdlParser::RuleInterface_element) {
        // generic_clause > generic_list > interface_list > interface_element
        antlr4::tree::ParseTree* up = ctx->parent;
        for (int i = 0; i < 2 && up != nullptr; ++i) up = up->parent;
        auto* clause = dynamic_cast<antlr4::ParserRuleContext*>(up);
        if (clause == nullptr) {
          kind = 0;
        } else if (clause->getRuleIndex() == VhdlParser::RuleGeneric_clause) {
          kind = vpiSrcVhdlGenericDecl;
        } else if (clause->getRuleIndex() != VhdlParser::RulePort_clause) {
          kind = 0;  // a subprogram's parameter
        }
      } else if (rule == VhdlParser::RuleFormal_part ||
                 rule == VhdlParser::RuleActual_part ||
                 rule == VhdlParser::RuleGeneric_map_aspect ||
                 rule == VhdlParser::RulePort_map_aspect ||
                 rule == VhdlParser::RuleExplicit_range) {
        name.clear();
      }
      if (name.empty() && kind != vpiSrcFormal && kind != vpiSrcActual &&
          kind != vpiSrcVhdlGenericMap && kind != vpiSrcVhdlPortMap &&
          kind != vpiSrcVhdlRange && kind != vpiSrcVhdlPositionalAssoc &&
          kind != 0) {
        nameCtx = firstIdentifier(ctx);
        // A statement is named only by its label (`L : ...`): an unlabeled
        // one's first identifier is its target or its sensitivity.
        if (nameCtx != nullptr &&
            (kind == vpiSrcVhdlConcurrentAssign || kind == vpiSrcVhdlProcess) &&
            !labels(nameCtx))
          nameCtx = nullptr;
        if (nameCtx != nullptr) name = nameCtx->getText();
      }

      if (kind != 0) {
        SourceStore::Node n;
        n.kind = kind;
        n.name = name;
        n.start = at(spanCtx->getStart()->getStartIndex());
        const antlr4::Token* stop = spanCtx->getStop();
        n.end =
            stop != nullptr && stop->getStopIndex() != INVALID_INDEX &&
                    stop->getStopIndex() >= spanCtx->getStart()->getStartIndex()
                ? at(stop->getStopIndex() + 1)
                : n.start;
        if (kind == vpiSrcVhdlUseClause || kind == vpiSrcVhdlLibraryClause ||
            kind == vpiSrcVhdlContextRef) {
          // What the clause names, as written: after its keyword, without
          // the semicolon.
          std::string_view text(*bytes);
          text = text.substr(n.start, n.end - n.start);
          size_t b = 0;
          while (b < text.size() &&
                 isalpha(static_cast<unsigned char>(text[b])))
            ++b;
          text = text.substr(b);
          if (!text.empty() && text.back() == ';') text.remove_suffix(1);
          n.name = trim(text);
          nameCtx = nullptr;
        }
        nodes->push_back(std::move(n));
        // The name, for a rename: its own node.
        if (nameCtx != nullptr && nameCtx->getStart() != nullptr &&
            nameCtx->getStop() != nullptr) {
          SourceStore::Node nn;
          nn.kind = vpiSrcName;
          nn.name = nameCtx->getText();
          nn.start = at(nameCtx->getStart()->getStartIndex());
          nn.end = at(nameCtx->getStop()->getStopIndex() + 1);
          if (nn.start >= nodes->back().start && nn.end <= nodes->back().end)
            nodes->push_back(std::move(nn));
        }
      }
    }
    for (antlr4::tree::ParseTree* c : ctx->children) walk(c);
  }
};

}  // namespace

void SourceStore::recordVhdl(int32_t file, antlr4::tree::ParseTree* tree,
                             const std::string& analyzed,
                             const std::string& unfiltered,
                             const std::vector<VhdlDirectiveLine>& directives) {
  std::lock_guard<std::mutex> lock(m_mutex);
  if (file < 0 || file >= static_cast<int32_t>(m_files.size())) return;
  File& f = m_files[file];
  // Offsets of the analyzed text (UTF-8, Latin-1 re-encoded) -> file bytes.
  std::vector<uint32_t> toFile(analyzed.size() + 1);
  if (f.utf8) {
    for (uint32_t i = 0; i <= analyzed.size(); ++i)
      toFile[i] = std::min<uint32_t>(i, static_cast<uint32_t>(f.bytes.size()));
  } else {
    uint32_t a = 0;
    for (uint32_t b = 0; b < f.bytes.size() && a < analyzed.size(); ++b) {
      const size_t n = static_cast<unsigned char>(f.bytes[b]) < 0x80 ? 1 : 2;
      for (size_t k = 0; k < n && a < analyzed.size(); ++k) toFile[a++] = b;
    }
    for (; a <= analyzed.size(); ++a)
      toFile[a] = static_cast<uint32_t>(f.bytes.size());
  }
  // The lexer's code points -> file bytes.
  VhdlWalker w;
  // The ANTLR input stream drops a UTF-8 byte order mark.
  const uint32_t bom = analyzed.compare(0, 3, "\xEF\xBB\xBF") == 0 ? 3 : 0;
  for (uint32_t i = bom; i < analyzed.size();) {
    w.cpToByte.push_back(toFile[i]);
    i +=
        static_cast<uint32_t>(utf8Len(static_cast<unsigned char>(analyzed[i])));
  }
  w.cpToByte.push_back(static_cast<uint32_t>(f.bytes.size()));
  w.nodes = &f.nodes;
  w.bytes = &f.bytes;
  if (tree != nullptr) w.walk(tree);

  // The conditional analysis: directives, and the lines left out.
  std::vector<uint32_t> groups;
  for (const VhdlDirectiveLine& d : directives) {
    Region r;
    r.start = toFile[std::min<size_t>(d.start, analyzed.size())];
    r.end = toFile[std::min<size_t>(d.end, analyzed.size())];
    if (!d.directive) {
      // Adjacent left-out lines are one region.
      if (!f.regions.empty() && f.regions.back().kind == vpiSrcInactive &&
          f.regions.back().end + 1 >= r.start &&
          f.regions.back().end <= r.start) {
        f.regions.back().end = r.end;
        continue;
      }
      r.kind = vpiSrcInactive;
      r.group = groups.empty() ? 0 : groups.back();
      f.regions.push_back(r);
      continue;
    }
    r.name = d.keyword;
    r.predicate = trim(d.condition);
    r.selected = d.activeAfter;
    if (d.keyword == "if") {
      groups.push_back(++m_groups);
      r.kind = vpiSrcCondDirective;
      r.group = groups.back();
    } else if ((d.keyword == "elsif" || d.keyword == "else" ||
                d.keyword == "end") &&
               !groups.empty()) {
      r.kind = vpiSrcCondDirective;
      r.group = groups.back();
      if (d.keyword == "end") {
        r.selected = true;
        groups.pop_back();
      }
    } else {
      r.kind = vpiSrcDirective;
    }
    f.regions.push_back(r);
  }
  // translate_off: what the filter blanked.
  if (unfiltered.size() == analyzed.size()) {
    size_t i = 0;
    while (i < analyzed.size()) {
      if (analyzed[i] == unfiltered[i]) {
        ++i;
        continue;
      }
      size_t j = i;
      // A run of changes, newlines kept by the filter included.
      while (j < analyzed.size() && (analyzed[j] != unfiltered[j] ||
                                     analyzed[j] == '\n' || analyzed[j] == ' '))
        ++j;
      while (j > i && analyzed[j - 1] == unfiltered[j - 1]) --j;
      Region r;
      r.kind = vpiSrcFiltered;
      r.name = "translate_off";
      r.start = toFile[i];
      r.end = toFile[j];
      f.regions.push_back(r);
      i = j;
    }
  }
}

// ------------------------------------------------- SV syntax (FileContent)

namespace {

int32_t svKind(VObjectType t) {
  switch (t) {
    case VObjectType::paModule_declaration:
      return vpiSrcSvModule;
    case VObjectType::paInterface_declaration:
      return vpiSrcSvInterface;
    case VObjectType::paProgram_declaration:
      return vpiSrcSvProgram;
    case VObjectType::paPackage_declaration:
      return vpiSrcSvPackage;
    case VObjectType::paClass_declaration:
      return vpiSrcSvClass;
    case VObjectType::paUdp_declaration:
      return vpiSrcSvPrimitive;
    case VObjectType::paChecker_declaration:
      return vpiSrcSvChecker;
    case VObjectType::paConfig_declaration:
      return vpiSrcSvConfig;
    case VObjectType::paModule_instantiation:
    case VObjectType::paUdp_instantiation:
    case VObjectType::paInterface_instantiation:
    case VObjectType::paProgram_instantiation:
    case VObjectType::paChecker_instantiation:
      return vpiSrcSvInstantiation;
    case VObjectType::paHierarchical_instance:
    case VObjectType::paUdp_instance:
      return vpiSrcSvInstance;
    case VObjectType::paNamed_port_connection:
      return vpiSrcSvNamedConn;
    case VObjectType::paOrdered_port_connection:
      return vpiSrcSvOrderedConn;
    case VObjectType::paNamed_parameter_assignment:
      return vpiSrcSvNamedParam;
    case VObjectType::paOrdered_parameter_assignment:
      return vpiSrcSvOrderedParam;
    case VObjectType::paAnsi_port_declaration:
    case VObjectType::paPort_declaration:
      return vpiSrcSvPortDecl;
    case VObjectType::paParameter_declaration:
    case VObjectType::paLocal_parameter_declaration:
      return vpiSrcSvParamDecl;
    case VObjectType::paNet_declaration:
      return vpiSrcSvNetDecl;
    case VObjectType::paData_declaration:
      return vpiSrcSvVarDecl;
    case VObjectType::paContinuous_assign:
      return vpiSrcSvContAssign;
    case VObjectType::paAlways_construct:
      return vpiSrcSvAlways;
    case VObjectType::paInitial_construct:
      return vpiSrcSvInitial;
    case VObjectType::paGenerate_region:
    case VObjectType::paLoop_generate_construct:
    case VObjectType::paConditional_generate_construct:
      return vpiSrcSvGenerate;
    case VObjectType::paPacked_dimension:
    case VObjectType::paUnpacked_dimension:
      return vpiSrcSvRange;
    case VObjectType::paFunction_declaration:
      return vpiSrcSvFunction;
    case VObjectType::paTask_declaration:
      return vpiSrcSvTask;
    case VObjectType::paPackage_import_declaration:
      return vpiSrcSvImport;
    case VObjectType::paType_declaration:
      return vpiSrcSvTypedef;
    default:
      return 0;
  }
}

// The first name under `id` (breadth first, a few levels).
NodeId firstName(const FileContent* fC, NodeId id) {
  std::vector<NodeId> level{id};
  for (int depth = 0; depth < 4 && !level.empty(); ++depth) {
    std::vector<NodeId> next;
    for (NodeId n : level) {
      for (NodeId c = fC->Child(n); c; c = fC->Sibling(c)) {
        if (fC->Type(c) == VObjectType::slStringConst) return c;
        next.push_back(c);
      }
    }
    level = std::move(next);
  }
  return InvalidNodeId;
}

// The descendants of `id` of one of `types` (breadth first, `depth`
// levels), not looking inside them.
std::vector<NodeId> descendants(const FileContent* fC, NodeId id,
                                std::initializer_list<VObjectType> types,
                                int depth) {
  std::vector<NodeId> out;
  std::vector<NodeId> level{id};
  for (int d = 0; d < depth && !level.empty(); ++d) {
    std::vector<NodeId> next;
    for (NodeId n : level) {
      for (NodeId c = fC->Child(n); c; c = fC->Sibling(c)) {
        if (std::find(types.begin(), types.end(), fC->Type(c)) != types.end())
          out.push_back(c);
        else
          next.push_back(c);
      }
    }
    level = std::move(next);
  }
  return out;
}

// The names a construct declares, as written: the first is the node's.
// A declaration list declares one per element (`logic a, b;`), a type
// declaration its type and its enumeration literals, a generate block its
// label.
std::vector<NodeId> declaredNames(const FileContent* fC, NodeId id) {
  std::vector<NodeId> out;
  auto firstChildName = [&](NodeId n) {
    NodeId c = fC->Child(n);
    if (c && fC->Type(c) == VObjectType::slStringConst) out.push_back(c);
  };
  switch (fC->Type(id)) {
    case VObjectType::paNet_declaration:
    case VObjectType::paData_declaration:
      for (NodeId a : descendants(fC, id,
                                  {VObjectType::paNet_decl_assignment,
                                   VObjectType::paVariable_decl_assignment},
                                  4))
        firstChildName(a);
      return out;
    case VObjectType::paParameter_declaration:
    case VObjectType::paLocal_parameter_declaration:
      for (NodeId a : descendants(fC, id,
                                  {VObjectType::paParam_assignment,
                                   VObjectType::paList_of_type_assignments},
                                  3)) {
        if (fC->Type(a) == VObjectType::paParam_assignment) {
          firstChildName(a);
          continue;
        }
        // `parameter type T = int, U = bit`: the names are its children.
        for (NodeId c = fC->Child(a); c; c = fC->Sibling(c))
          if (fC->Type(c) == VObjectType::slStringConst) out.push_back(c);
      }
      return out;
    case VObjectType::paPort_declaration:
      for (NodeId l :
           descendants(fC, id,
                       {VObjectType::paList_of_port_identifiers,
                        VObjectType::paList_of_variable_identifiers,
                        VObjectType::paList_of_variable_port_identifiers},
                       3))
        for (NodeId c = fC->Child(l); c; c = fC->Sibling(c))
          if (fC->Type(c) == VObjectType::slStringConst) out.push_back(c);
      if (out.empty())
        if (NodeId n = firstName(fC, id)) out.push_back(n);
      return out;
    case VObjectType::paType_declaration: {
      // The type's own name is a direct child (after its data type).
      for (NodeId c = fC->Child(id); c; c = fC->Sibling(c))
        if (fC->Type(c) == VObjectType::slStringConst) {
          out.push_back(c);
          break;
        }
      for (NodeId e :
           descendants(fC, id, {VObjectType::paEnum_name_declaration}, 4))
        firstChildName(e);
      return out;
    }
    case VObjectType::paLoop_generate_construct:
    case VObjectType::paConditional_generate_construct:
      for (NodeId b :
           descendants(fC, id, {VObjectType::paGenerate_begin_end_block}, 5)) {
        firstChildName(b);
        break;
      }
      return out;
    default:
      if (NodeId n = firstName(fC, id)) out.push_back(n);
      return out;
  }
}

}  // namespace

void SourceStore::recordSvParse(Design* design) {
  if (design == nullptr) return;
  {
    std::lock_guard<std::mutex> lock(m_mutex);
    indexExpansionsLocked();
  }
  for (const auto& [id, fC] : design->getAllFileContents())
    if (fC != nullptr) recordSvFileContent(fC);
}

void SourceStore::recordSvFileContent(const FileContent* fC) {
  std::lock_guard<std::mutex> lock(m_mutex);
  const std::vector<VObject>& objects = fC->getVObjects();
  std::set<int32_t> seen;
  for (size_t i = 0; i < objects.size(); ++i) {
    const NodeId id(static_cast<RawNodeId>(i));
    const VObjectType type = fC->Type(id);
    int32_t kind = svKind(type);
    // A positional instance of an unknown module parses as a primitive's:
    // its #(...) is a delay and its connections are bare expressions.
    NodeId parent = fC->Parent(id);
    const VObjectType ptype =
        parent ? fC->Type(parent) : VObjectType::sl_INVALID_;
    // Each value of the delay is one parameter (the instantiation is
    // retyped to the definition's kind once it is bound).
    if (kind == 0 && ptype == VObjectType::paDelay2 &&
        (type == VObjectType::paMintypmax_expression ||
         type == VObjectType::paDelay_value) &&
        fC->Parent(parent) &&
        svKind(fC->Type(fC->Parent(parent))) == vpiSrcSvInstantiation)
      kind = vpiSrcSvOrderedParam;
    if (kind == 0 && ptype == VObjectType::paUdp_instance &&
        type != VObjectType::paName_of_instance)
      kind = vpiSrcSvOrderedConn;
    if (kind == vpiSrcSvVarDecl && fC->Child(id) &&
        (fC->Type(fC->Child(id)) == VObjectType::paType_declaration ||
         fC->Type(fC->Child(id)) == VObjectType::paPackage_import_declaration))
      kind = 0;  // the type declaration or the import is the node
    // Every identifier as written, a reference's as much as a
    // declaration's: what a rename edits.
    if (type == VObjectType::slStringConst) {
      const int32_t file = fileIndexLocked(fC->getFileId(id));
      if (file < 0 || m_files[file].language == Language::VHDL) continue;
      File& f = m_files[file];
      Node nn;
      nn.kind = vpiSrcReference;  // a declaration's own is its name node
      nn.start = offsetLocked(f, fC->Line(id), fC->Column(id));
      nn.end = offsetLocked(f, fC->EndLine(id), fC->EndColumn(id), true);
      if (nn.start >= nn.end || nn.end > f.bytes.size()) continue;
      const std::string_view written(f.bytes.data() + nn.start,
                                     nn.end - nn.start);
      const std::string_view sym = fC->SymName(id);
      if (written != sym && !(written.size() == sym.size() + 1 &&
                              written[0] == '\\' && written.substr(1) == sym))
        continue;
      nn.name = written;
      f.nodes.push_back(std::move(nn));
      seen.insert(file);
      continue;
    }
    if (kind == 0) continue;
    const int32_t file = fileIndexLocked(fC->getFileId(id));
    if (file < 0) continue;
    File& f = m_files[file];
    // The recorded file's own records only: they are taken once.
    if (f.language == Language::VHDL) continue;
    Node n;
    n.kind = kind;
    n.start = offsetLocked(f, fC->Line(id), fC->Column(id));
    // A parameter declaration's semicolon is its parent's: the node is the
    // whole declaration, like a net's or a variable's.
    // So is a non-ANSI port declaration's.
    const NodeId last =
        (kind == vpiSrcSvParamDecl &&
         ptype == VObjectType::paPackage_or_generate_item_declaration) ||
                (kind == vpiSrcSvPortDecl &&
                 ptype == VObjectType::paModule_item)
            ? parent
            : id;
    n.end = offsetLocked(f, fC->EndLine(last), fC->EndColumn(last), true);
    if (n.end < n.start) continue;
    std::string_view text(f.bytes.data() + n.start, n.end - n.start);
    if (kind == vpiSrcSvNamedConn) {
      if (text.find(".*") != std::string_view::npos)
        kind = n.kind = vpiSrcSvWildcardConn;
      else if (text.find('(') == std::string_view::npos)
        kind = n.kind = vpiSrcSvDotNameConn;
    }
    std::vector<NodeId> names;
    if (kind != vpiSrcSvOrderedConn && kind != vpiSrcSvOrderedParam &&
        kind != vpiSrcSvRange && kind != vpiSrcSvContAssign &&
        kind != vpiSrcSvAlways && kind != vpiSrcSvInitial &&
        kind != vpiSrcSvImport)
      names = declaredNames(fC, id);
    if (!names.empty()) n.name = fC->SymName(names.front());
    const uint32_t nodeStart = n.start, nodeEnd = n.end;
    f.nodes.push_back(std::move(n));
    // Each name, for a rename: its own node (an instantiation's is the
    // module's, part of no instance).  An escaped identifier is written
    // with its backslash.
    for (NodeId nameId : names) {
      if (fC->getFileId(nameId) != fC->getFileId(id)) continue;
      Node nn;
      nn.kind = vpiSrcName;
      nn.start = offsetLocked(f, fC->Line(nameId), fC->Column(nameId));
      nn.end =
          offsetLocked(f, fC->EndLine(nameId), fC->EndColumn(nameId), true);
      if (nn.start >= nn.end || nn.start < nodeStart || nn.end > nodeEnd)
        continue;
      const std::string_view written(f.bytes.data() + nn.start,
                                     nn.end - nn.start);
      const std::string_view sym = fC->SymName(nameId);
      if (written != sym && !(written.size() == sym.size() + 1 &&
                              written[0] == '\\' && written.substr(1) == sym))
        continue;
      nn.name = written;
      f.nodes.push_back(std::move(nn));
    }
    seen.insert(file);
  }
  // A file parsed in two compilation units: one copy of each node.
  for (int32_t file : seen) {
    std::vector<Node>& nodes = m_files[file].nodes;
    std::stable_sort(nodes.begin(), nodes.end(),
                     [](const Node& a, const Node& b) {
                       if (a.start != b.start) return a.start < b.start;
                       if (a.end != b.end) return a.end > b.end;
                       return a.kind < b.kind;
                     });
    nodes.erase(std::unique(nodes.begin(), nodes.end(),
                            [](const Node& a, const Node& b) {
                              return a.start == b.start && a.end == b.end &&
                                     a.kind == b.kind && a.name == b.name;
                            }),
                nodes.end());
  }
}

// ----------------------------------------------------------- UHDM output

namespace {

int32_t roleOf(const UHDM::any* o, bool designUnit) {
  switch (o->UhdmType()) {
    case UHDM::UHDM_OBJECT_TYPE::uhdmmodule_inst:
    case UHDM::UHDM_OBJECT_TYPE::uhdminterface_inst:
    case UHDM::UHDM_OBJECT_TYPE::uhdmprogram:
    case UHDM::UHDM_OBJECT_TYPE::uhdmudp_defn:
    case UHDM::UHDM_OBJECT_TYPE::uhdmclass_defn:
      return designUnit ? vpiRoleDesignUnit : vpiRoleInstance;
    case UHDM::UHDM_OBJECT_TYPE::uhdmpackage:
      return vpiRoleDesignUnit;  // never instantiated
    case UHDM::UHDM_OBJECT_TYPE::uhdmref_module:
    case UHDM::UHDM_OBJECT_TYPE::uhdmgen_scope_array:
      return vpiRoleInstance;
    case UHDM::UHDM_OBJECT_TYPE::uhdmport:
      return vpiRoleConnection;
    case UHDM::UHDM_OBJECT_TYPE::uhdmparam_assign:
    case UHDM::UHDM_OBJECT_TYPE::uhdmdef_param:
      return vpiRoleParamOverride;
    case UHDM::UHDM_OBJECT_TYPE::uhdmrange:
      return vpiRoleRange;
    case UHDM::UHDM_OBJECT_TYPE::uhdmcont_assign:
    case UHDM::UHDM_OBJECT_TYPE::uhdmalways:
    case UHDM::UHDM_OBJECT_TYPE::uhdminitial:
    case UHDM::UHDM_OBJECT_TYPE::uhdmfinal_stmt:
      return vpiRoleStatement;
    case UHDM::UHDM_OBJECT_TYPE::uhdmlogic_net:
    case UHDM::UHDM_OBJECT_TYPE::uhdmlogic_var:
    case UHDM::UHDM_OBJECT_TYPE::uhdmparameter:
    case UHDM::UHDM_OBJECT_TYPE::uhdmio_decl:
    case UHDM::UHDM_OBJECT_TYPE::uhdmtask:
    case UHDM::UHDM_OBJECT_TYPE::uhdmfunction:
    case UHDM::UHDM_OBJECT_TYPE::uhdmtype_parameter:
    case UHDM::UHDM_OBJECT_TYPE::uhdmenum_const:
    case UHDM::UHDM_OBJECT_TYPE::uhdmtypespec_member:
    case UHDM::UHDM_OBJECT_TYPE::uhdmmodport:
      return vpiRoleDeclaration;
    default:
      // Every kind of net or variable is declared.
      if (::any_cast<const UHDM::nets*>(o) != nullptr ||
          ::any_cast<const UHDM::variables*>(o) != nullptr)
        return vpiRoleDeclaration;
      return vpiRoleExpression;
  }
}

// Objects that get a link to the text that contains them when no node is
// exactly theirs.
bool linkContaining(const UHDM::any* o) {
  switch (o->UhdmType()) {
    case UHDM::UHDM_OBJECT_TYPE::uhdmmodule_inst:
    case UHDM::UHDM_OBJECT_TYPE::uhdminterface_inst:
    case UHDM::UHDM_OBJECT_TYPE::uhdmref_module:
    case UHDM::UHDM_OBJECT_TYPE::uhdmport:
    case UHDM::UHDM_OBJECT_TYPE::uhdmparam_assign:
    case UHDM::UHDM_OBJECT_TYPE::uhdmcont_assign:
    case UHDM::UHDM_OBJECT_TYPE::uhdmalways:
    case UHDM::UHDM_OBJECT_TYPE::uhdminitial:
    case UHDM::UHDM_OBJECT_TYPE::uhdmio_decl:
    case UHDM::UHDM_OBJECT_TYPE::uhdmrange:
    case UHDM::UHDM_OBJECT_TYPE::uhdmgen_scope_array:
    case UHDM::UHDM_OBJECT_TYPE::uhdmdef_param:
      return true;
    default:
      return false;
  }
}

// An instance of a module, an interface or a program.
bool isInstanceObject(const UHDM::any* o) {
  switch (o->UhdmType()) {
    case UHDM::UHDM_OBJECT_TYPE::uhdmmodule_inst:
    case UHDM::UHDM_OBJECT_TYPE::uhdminterface_inst:
    case UHDM::UHDM_OBJECT_TYPE::uhdmprogram:
      return !o->VpiName().empty();
    default:
      return false;
  }
}

// The comment next to filtered text at `at` that turns the filter on
// (`before`: the last comment before it, which must name translate_off) or
// off (the first one after it, naming translate_on): [start, end) without
// its newline.
bool pragmaComment(const SourceStore::File& f, uint32_t at, bool before,
                   uint32_t& start, uint32_t& end) {
  const std::string& b = f.bytes;
  const bool vhdl = f.language == SourceStore::Language::VHDL;
  const std::string_view lead = vhdl ? "--" : "//";
  if (at > b.size()) return false;
  if (before) {
    // The line before the text, without its line ending.
    size_t e = at;
    while (e > 0 && isspace(static_cast<unsigned char>(b[e - 1]))) --e;
    size_t s0 = e;
    while (s0 > 0 && b[s0 - 1] != '\n' && b[s0 - 1] != '\r') --s0;
    const size_t c = b.find(lead, s0);
    if (c == std::string::npos || c >= e) return false;
    if (b.substr(c, e - c).find("translate_off") == std::string::npos)
      return false;
    start = static_cast<uint32_t>(c);
    end = static_cast<uint32_t>(e);
    return true;
  }
  size_t s0 = at;
  while (s0 < b.size() && isspace(static_cast<unsigned char>(b[s0]))) ++s0;
  if (b.compare(s0, lead.size(), lead) != 0) return false;
  size_t e = b.find_first_of("\r\n", s0);
  if (e == std::string::npos) e = b.size();
  while (e > s0 && isspace(static_cast<unsigned char>(b[e - 1]))) --e;
  if (b.substr(s0, e - s0).find("translate_on") == std::string::npos)
    return false;
  start = static_cast<uint32_t>(s0);
  end = static_cast<uint32_t>(e);
  return true;
}

// `word` appears in `text` as a whole identifier.
bool containsWord(std::string_view text, std::string_view word) {
  auto isId = [](char ch) {
    return std::isalnum(static_cast<unsigned char>(ch)) || ch == '_' ||
           ch == '$';
  };
  for (size_t p = text.find(word); p != std::string_view::npos;
       p = text.find(word, p + 1))
    if ((p == 0 || !isId(text[p - 1])) &&
        (p + word.size() == text.size() || !isId(text[p + word.size()])))
      return true;
  return false;
}

// A use of a named object whose text starts with the name: a select of
// it, a call of it, an import of a package.
bool isSelect(const UHDM::any* o) {
  switch (o->UhdmType()) {
    case UHDM::UHDM_OBJECT_TYPE::uhdmbit_select:
    case UHDM::UHDM_OBJECT_TYPE::uhdmpart_select:
    case UHDM::UHDM_OBJECT_TYPE::uhdmindexed_part_select:
    case UHDM::UHDM_OBJECT_TYPE::uhdmvar_select:
    case UHDM::UHDM_OBJECT_TYPE::uhdmfunc_call:
    case UHDM::UHDM_OBJECT_TYPE::uhdmtask_call:
    case UHDM::UHDM_OBJECT_TYPE::uhdmimport_typespec:
      return !o->VpiName().empty();
    default:
      return false;
  }
}

// VHDL text without its case, white space and comments: two spellings of
// one specification are the same.
std::string vhdlCanonical(std::string_view text) {
  std::string out;
  for (size_t i = 0; i < text.size(); ++i) {
    if (text.compare(i, 2, "--") == 0) {
      while (i < text.size() && text[i] != '\n') ++i;
      continue;
    }
    const unsigned char ch = static_cast<unsigned char>(text[i]);
    if (!isspace(ch)) out += static_cast<char>(std::tolower(ch));
  }
  return out;
}

// A name without its scope (`pkg::name` -> `name`).
std::string_view unqualified(std::string_view name) {
  const size_t p = name.rfind("::");
  return p == std::string_view::npos ? name : name.substr(p + 2);
}

// Two names are the same; VHDL's in any case.
bool sameName(std::string_view a, std::string_view b, bool anyCase) {
  if (a.size() != b.size()) return false;
  for (size_t i = 0; i < a.size(); ++i) {
    const unsigned char x = static_cast<unsigned char>(a[i]);
    const unsigned char y = static_cast<unsigned char>(b[i]);
    if (x != y && !(anyCase && std::tolower(x) == std::tolower(y)))
      return false;
  }
  return true;
}

// The instance an elaborated object belongs to (a package's object: the
// package).
std::string_view instancePath(const UHDM::any* o) {
  for (const UHDM::any* p = o; p != nullptr; p = p->VpiParent()) {
    if (p->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmmodule_inst ||
        p->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdminterface_inst ||
        p->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmprogram ||
        p->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmpackage) {
      const UHDM::instance* inst = static_cast<const UHDM::instance*>(p);
      // A package's full name is `pk::`: its path is its name.
      if (p->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmpackage &&
          !inst->VpiName().empty())
        return inst->VpiName();
      if (!inst->VpiFullName().empty()) return inst->VpiFullName();
      if (!inst->VpiName().empty()) return inst->VpiName();
    }
  }
  return {};
}

}  // namespace

void SourceStore::writeUhdm(UHDM::Serializer& s, UHDM::design* d,
                            SymbolTable* symbols, PathId synthetic) {
  if (d == nullptr) return;
  std::lock_guard<std::mutex> lock(m_mutex);
  indexExpansionsLocked();
  FileSystem* const fs = FileSystem::getInstance();

  // What the design holds, before the view is added.
  std::vector<const UHDM::any*> all;
  {
    UHDM::UhdmListener l;
    l.listenDesign(d);
    all.assign(l.getVisited().begin(), l.getVisited().end());
  }
  // An object is elaborated when its outermost enclosing instance (or
  // package) is a top one: the definitions hang from the design directly.
  std::set<const UHDM::any*> tops;
  if (d->TopModules() != nullptr)
    tops.insert(d->TopModules()->begin(), d->TopModules()->end());
  if (d->TopPackages() != nullptr)
    tops.insert(d->TopPackages()->begin(), d->TopPackages()->end());
  auto isElaboratedObject = [&](const UHDM::any* o) {
    const UHDM::any* outer = nullptr;
    for (const UHDM::any* p = o; p != nullptr; p = p->VpiParent()) {
      switch (p->UhdmType()) {
        case UHDM::UHDM_OBJECT_TYPE::uhdmmodule_inst:
        case UHDM::UHDM_OBJECT_TYPE::uhdminterface_inst:
        case UHDM::UHDM_OBJECT_TYPE::uhdmprogram:
        case UHDM::UHDM_OBJECT_TYPE::uhdmpackage:
          outer = p;
          break;
        default:
          break;
      }
    }
    return outer != nullptr && tops.count(outer) != 0;
  };

  // A location in a macro expansion is not exact (the expanded text has no
  // columns of its own): a span that starts or ends inside an expansion
  // takes all of it.
  std::vector<std::vector<std::pair<uint32_t, uint32_t>>> expansions(
      m_files.size());
  for (const Occurrence& o : m_occurrences)
    if (o.kind == vpiSrcMacroExpansion && o.file >= 0)
      expansions[o.file].emplace_back(o.start, o.end);
  auto widen = [&](int32_t file, uint32_t& start, uint32_t& end) {
    for (const auto& [s0, e0] : expansions[file]) {
      if (s0 < start && start < e0) start = s0;
      if (s0 < end && end < e0) end = e0;
    }
  };
  for (size_t i = 0; i < m_files.size(); ++i)
    for (Node& n : m_files[i].nodes)
      widen(static_cast<int32_t>(i), n.start, n.end);

  UHDM::source_view* view = s.MakeSource_view();
  view->VpiParent(d);
  view->VpiSourceFormatVersion(kFormatVersion);
  auto* files = s.MakeSource_fileVec();
  view->Source_files(files);

  std::unordered_map<std::string, int32_t> byPath;
  std::vector<UHDM::source_file*> uFiles;
  std::vector<std::vector<UHDM::source_node*>> uNodes(m_files.size());
  std::vector<std::vector<UHDM::source_region*>> uRegions(m_files.size());
  std::vector<std::vector<int32_t>> parents(m_files.size());
  for (size_t i = 0; i < m_files.size(); ++i) {
    File& f = m_files[i];
    UHDM::source_file* sf = s.MakeSource_file();
    sf->VpiParent(view);
    const std::string_view name = fs->toPath(f.id);
    sf->VpiName(name);
    const std::string physical = fs->toPlatformAbsPath(f.id).string();
    sf->VpiPhysicalPath(physical);
    // A header is SystemVerilog too (its include occurrences say where it
    // is read).
    sf->VpiLanguage(f.language == Language::VHDL ? vpiVhdlLanguage
                                                 : vpiSystemVerilogLanguage);
    sf->VhpiLibLogicalNameP(f.library);
    sf->VpiSourceContent(f.bytes);
    sf->VpiContentHash(fnv1a64(f.bytes));
    sf->VpiEncoding(f.encoding);
    sf->VpiFileOrder(f.order);
    sf->VpiSynthetic(synthetic && f.id == synthetic);
    byPath.emplace(std::string(name), static_cast<int32_t>(i));
    byPath.emplace(physical, static_cast<int32_t>(i));
    files->push_back(sf);
    uFiles.push_back(sf);

    // A declaration built by a macro body is located in the body, but its
    // end column counts the EXPANDED text (`m_``x` is written, `m_2` read):
    // it ends at its `;` in the body.  The name it declares is not written
    // there, so the node has none, and every expansion shares it.
    for (Node& n : f.nodes) {
      if (n.kind != vpiSrcSvNetDecl && n.kind != vpiSrcSvVarDecl &&
          n.kind != vpiSrcSvParamDecl && n.kind != vpiSrcSvContAssign &&
          n.kind != vpiSrcSvTypedef)
        continue;
      for (const Region& r : f.regions) {
        if (r.kind != vpiSrcMacroDefinition || n.start < r.start ||
            n.end > r.end)
          continue;
        if (n.end > n.start && f.bytes[n.end - 1] != ';') {
          const size_t semi = f.bytes.find(';', n.end);
          if (semi != std::string::npos && semi < r.end)
            n.end = static_cast<uint32_t>(semi + 1);
        }
        const std::string_view text(f.bytes.data() + n.start, n.end - n.start);
        if (!n.name.empty() && !containsWord(text, n.name)) n.name.clear();
        break;
      }
    }
    // Nodes: each under the innermost node that contains it.
    std::stable_sort(f.nodes.begin(), f.nodes.end(),
                     [](const Node& a, const Node& b) {
                       if (a.start != b.start) return a.start < b.start;
                       return a.end > b.end;
                     });
    // One copy of a node recorded twice; an identifier that is a
    // declaration's name is that name, not a reference.  The order of the
    // other nodes on the same text is kept.
    {
      auto isName = [](int32_t k) {
        return k == vpiSrcName || k == vpiSrcReference;
      };
      std::vector<Node> kept;
      kept.reserve(f.nodes.size());
      size_t group = 0;
      for (Node& n : f.nodes) {
        if (group < kept.size() &&
            (kept[group].start != n.start || kept[group].end != n.end))
          group = kept.size();
        bool duplicate = false;
        for (size_t g = group; g < kept.size() && !duplicate; ++g) {
          Node& k = kept[g];
          if (k.name != n.name) continue;
          if (k.kind == n.kind) {
            duplicate = true;
          } else if (isName(k.kind) && isName(n.kind)) {
            duplicate = true;
            k.kind = vpiSrcName;
          }
        }
        if (!duplicate) kept.push_back(std::move(n));
      }
      f.nodes = std::move(kept);
    }
    std::vector<std::pair<uint32_t, int32_t>> stack;
    parents[i].reserve(f.nodes.size());
    for (const Node& n : f.nodes) {
      UHDM::source_node* sn = s.MakeSource_node();
      sn->VpiSourceKind(n.kind);
      if (!n.name.empty()) sn->VpiName(n.name);
      sn->VpiStartOffset(n.start);
      sn->VpiEndOffset(n.end);
      sn->Source_file(sf);
      while (!stack.empty() && stack.back().first < n.end) stack.pop_back();
      parents[i].push_back(stack.empty() ? -1 : stack.back().second);
      if (stack.empty()) {
        if (sf->Source_nodes() == nullptr)
          sf->Source_nodes(s.MakeSource_nodeVec());
        sf->Source_nodes()->push_back(sn);
        sn->VpiParent(sf);
      } else {
        UHDM::source_node* p = uNodes[i][stack.back().second];
        if (p->Source_nodes() == nullptr)
          p->Source_nodes(s.MakeSource_nodeVec());
        p->Source_nodes()->push_back(sn);
        sn->VpiParent(p);
      }
      stack.emplace_back(n.end, static_cast<int32_t>(uNodes[i].size()));
      uNodes[i].push_back(sn);
    }
  }

  // Occurrences, then regions (a region names its include occurrence).
  std::vector<UHDM::source_occurrence*> uOcc;
  for (const Occurrence& o : m_occurrences) {
    UHDM::source_occurrence* so = s.MakeSource_occurrence();
    so->VpiSourceKind(o.kind);
    if (!o.name.empty()) so->VpiName(o.name);
    so->VpiStartOffset(o.start);
    so->VpiEndOffset(o.end);
    if (o.file >= 0) {
      UHDM::source_file* sf = uFiles[o.file];
      so->Source_file(sf);
      so->VpiParent(sf);
      if (sf->Source_occurrences() == nullptr)
        sf->Source_occurrences(s.MakeSource_occurrenceVec());
      sf->Source_occurrences()->push_back(so);
    }
    if (o.target) {
      const int32_t t = fileIndexLocked(o.target);
      if (t >= 0) so->Target_file(uFiles[t]);
    }
    uOcc.push_back(so);
  }
  for (size_t k = 0; k < m_occurrences.size(); ++k) {
    const int32_t p = m_occurrences[k].parent;
    if (p >= 0 && p < static_cast<int32_t>(uOcc.size()))
      uOcc[k]->Parent_occurrence(uOcc[p]);
  }
  // The pragma comments around filtered text are directives: an edit that
  // unwraps the text removes them.
  for (File& f : m_files) {
    std::vector<Region> pragmas;
    for (const Region& r : f.regions)
      if (r.kind == vpiSrcFiltered)
        for (const bool off : {true, false}) {
          Region d;
          if (pragmaComment(f, off ? r.start : r.end, off, d.start, d.end)) {
            d.kind = vpiSrcDirective;
            d.name = off ? "translate_off" : "translate_on";
            d.selected = true;
            pragmas.push_back(d);
          }
        }
    f.regions.insert(f.regions.end(), pragmas.begin(), pragmas.end());
  }
  // Macro definitions by name: the last one read, else any.
  std::unordered_map<std::string, UHDM::source_region*> macroDefs;
  for (size_t i = 0; i < m_files.size(); ++i) {
    UHDM::source_file* sf = uFiles[i];
    for (const Region& r : m_files[i].regions) {
      UHDM::source_region* sr = s.MakeSource_region();
      sr->VpiParent(sf);
      sr->VpiSourceKind(r.kind);
      if (!r.name.empty()) sr->VpiName(r.name);
      sr->VpiStartOffset(r.start);
      sr->VpiEndOffset(r.end);
      if (!r.predicate.empty()) sr->VpiPredicate(r.predicate);
      sr->VpiSelected(r.selected);
      if (r.group != 0) sr->VpiRegionGroup(r.group);
      sr->Source_file(sf);
      if (r.occurrence >= 0 && r.occurrence < static_cast<int32_t>(uOcc.size()))
        sr->Source_occurrence(uOcc[r.occurrence]);
      if (sf->Source_regions() == nullptr)
        sf->Source_regions(s.MakeSource_regionVec());
      sf->Source_regions()->push_back(sr);
      if (r.kind == vpiSrcMacroDefinition && !r.name.empty()) {
        auto it = macroDefs.find(r.name);
        if (it == macroDefs.end() || r.selected) macroDefs[r.name] = sr;
      }
      uRegions[i].push_back(sr);
    }
  }
  for (size_t k = 0; k < m_occurrences.size(); ++k) {
    if (m_occurrences[k].kind != vpiSrcMacroExpansion) continue;
    auto it = macroDefs.find(m_occurrences[k].name);
    if (it != macroDefs.end()) uOcc[k]->Definition(it->second);
  }

  // Build settings.
  auto* settings = s.MakeBuild_settingVec();
  view->Build_settings(settings);
  auto addSetting = [&](int32_t kind, std::string_view name,
                        std::string_view value, std::string_view origin) {
    UHDM::build_setting* b = s.MakeBuild_setting();
    b->VpiParent(view);
    b->VpiSourceKind(kind);
    if (!name.empty()) b->VpiName(name);
    b->VpiSettingValue(value);
    b->VpiSettingOrigin(origin);
    settings->push_back(b);
    return b;
  };
  if (m_clp != nullptr) {
    if (symbols != nullptr) {
      for (const auto& [sym, value] : m_clp->getDefineList())
        addSetting(vpiSrcSettingDefine, symbols->getSymbol(sym), value,
                   "command line");
      for (const auto& [sym, value] : m_clp->getParamList())
        addSetting(vpiSrcSettingParam, symbols->getSymbol(sym), value,
                   "command line");
    }
    for (const PathId& p : m_clp->getIncludePaths())
      addSetting(vpiSrcSettingIncdir, "", fs->toPath(p), "command line");
    for (const auto& [name, value] : m_clp->getVhdlCondIdentifiers())
      addSetting(vpiSrcSettingVhdlCond, name, value, "command line");
    for (const PathId& p : m_clp->getLibraryFiles())
      addSetting(vpiSrcSettingLibFile, "", fs->toPath(p), "command line");
    for (const std::string& t :
         const_cast<CommandLineParser*>(m_clp)->getTopLevelModules())
      addSetting(vpiSrcSettingTop, "", t, "command line");
    addSetting(vpiSrcSettingCommandLine, "", m_clp->getExeCommand(),
               "command line");
  }
  for (size_t i = 0; i < m_files.size(); ++i) {
    if (m_files[i].library.empty()) continue;
    UHDM::build_setting* b =
        addSetting(vpiSrcSettingLibrary, "", m_files[i].library, "library");
    b->Source_file(uFiles[i]);
  }
  // -link: the settings of the -sepcomp step each file was analyzed or
  // preprocessed in, which -link applies to that file only (#4615, #4616).
  if (m_clp != nullptr) {
    for (size_t i = 0; i < m_files.size(); ++i) {
      const PathId id = m_files[i].id;
      if (const auto* conds = m_clp->getVhdlFileConditions(id))
        for (const auto& [name, value] : *conds)
          addSetting(vpiSrcSettingVhdlCond, name, value, "command line")
              ->Source_file(uFiles[i]);
      const CommandLineParser::SvFileSettings* sv =
          m_clp->getSvFileSettings(id);
      if (sv == nullptr) continue;
      if (symbols != nullptr)
        for (const auto& [sym, value] : sv->defines)
          addSetting(vpiSrcSettingDefine, symbols->getSymbol(sym), value,
                     "command line")
              ->Source_file(uFiles[i]);
      for (const PathId& p : sv->includePaths)
        addSetting(vpiSrcSettingIncdir, "", fs->toPath(p), "command line")
            ->Source_file(uFiles[i]);
    }
  }

  // Links.
  auto* links = s.MakeSource_linkVec();
  view->Source_links(links);
  // Only the semantic objects of the source_linked_group are linked: a VHDL
  // record aggregate's named association (a tagged_pattern) or a case item
  // is not, its expressions are linked on their own. The group check reports
  // the objects it refuses: it runs with the reports off.
  {
    const UHDM::ErrorHandler handler = s.GetErrorHandler();
    s.SetErrorHandler([](UHDM::ErrorType, const std::string&, const UHDM::any*,
                         const UHDM::any*) {});
    all.erase(
        std::remove_if(all.begin(), all.end(),
                       [](const UHDM::any* o) {
                         return !UHDM::source_linked_groupGroupCompliant(o);
                       }),
        all.end());
    s.SetErrorHandler(handler);
  }
  for (const UHDM::any* o : all) {
    const std::string_view file = o->VpiFile();
    if (file.empty() || o->VpiLineNo() == 0) continue;
    auto it = byPath.find(std::string(file));
    if (it == byPath.end()) continue;
    const int32_t fi = it->second;
    const File& f = m_files[fi];
    uint32_t start = offsetLocked(f, o->VpiLineNo(), o->VpiColumnNo());
    uint32_t end =
        o->VpiEndLineNo() == 0
            ? start
            : offsetLocked(f, o->VpiEndLineNo(), o->VpiEndColumnNo(), true);
    const uint32_t start0 = start;
    const uint32_t end0 = end;
    widen(fi, start, end);
    // A location in an expansion: the object is the macro's (an expansion
    // on one line maps every column of its text onto the whole call).
    bool inMacro = start != start0 || end != end0;
    for (const auto& [s0, e0] : expansions[fi])
      if (s0 <= start && end <= e0 && s0 < e0) inMacro = true;
    // The node that is exactly the object's text, else the innermost one
    // that contains it.
    int32_t exact = -1;
    int32_t containing = -1;
    auto ub =
        std::upper_bound(f.nodes.begin(), f.nodes.end(), start,
                         [](uint32_t v, const Node& n) { return v < n.start; });
    // The last node starting at or before the object: the innermost node
    // that contains the object is it or one of its ancestors.
    for (int32_t c = static_cast<int32_t>(ub - f.nodes.begin()) - 1; c >= 0;
         c = parents[fi][c]) {
      const Node& n = f.nodes[c];
      if (n.start <= start && end <= n.end) {
        containing = c;
        break;
      }
    }
    // Nodes that start where the object does, from the innermost out.
    for (int32_t c = containing; c >= 0 && f.nodes[c].start == start;
         c = parents[fi][c]) {
      if (f.nodes[c].end == end) {
        exact = c;
        break;
      }
    }
    // A named reference or select is exactly an identifier only when it is
    // its own name: a select located at its index (`v[gi]` in a generate
    // scope is located at `gi`) is merely contained there.
    if (exact >= 0 &&
        (f.nodes[exact].kind == vpiSrcName ||
         f.nodes[exact].kind == vpiSrcReference) &&
        !o->VpiName().empty() &&
        (o->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmref_obj || isSelect(o)) &&
        !sameName(f.nodes[exact].name, unqualified(o->VpiName()),
                  f.language == Language::VHDL) &&
        !sameName(f.nodes[exact].name, "\\" + std::string(o->VpiName()),
                  false)) {
      containing = parents[fi][exact];
      exact = -1;
    }
    // A select or a call located at its whole text (`v[3:0]`, `f(a)`) is
    // linked to the identifier it starts with.
    if (exact < 0 && isSelect(o) && containing >= 0) {
      const bool vhdl = f.language == Language::VHDL;
      for (int32_t j = containing; j < static_cast<int32_t>(f.nodes.size()) &&
                                   f.nodes[j].start <= start;
           ++j)
        if (f.nodes[j].start == start &&
            (f.nodes[j].kind == vpiSrcReference ||
             f.nodes[j].kind == vpiSrcName) &&
            sameName(f.nodes[j].name, unqualified(o->VpiName()), vhdl)) {
          exact = j;
          break;
        }
      // Located at its index (`v[gi]` at `gi`): the base is the identifier
      // of its name just before the `[`.
      if (exact < 0 && !vhdl) {
        uint32_t b = start;
        while (b > 0 && isspace(static_cast<unsigned char>(f.bytes[b - 1])))
          --b;
        if (b > 0 && f.bytes[b - 1] == '[') {
          --b;
          while (b > 0 && isspace(static_cast<unsigned char>(f.bytes[b - 1])))
            --b;
          for (int32_t j = containing;
               j < static_cast<int32_t>(f.nodes.size()) && f.nodes[j].start < b;
               ++j)
            if (f.nodes[j].end == b && f.nodes[j].kind == vpiSrcReference &&
                sameName(f.nodes[j].name, o->VpiName(), false))
              exact = j;
        }
      }
    }
    const bool isElaborated = isElaboratedObject(o);
    // A location in a macro's definition: the object comes from the body
    // of a multi-line macro (its tokens keep their definition's place).
    bool inDefinition = false;
    for (const Region& r : f.regions)
      if (r.kind == vpiSrcMacroDefinition && r.start <= start && end <= r.end) {
        inDefinition = true;
        break;
      }
    // A type declared by a typedef is located at its data type: the
    // typedef of that name is its text.
    bool typedefOf = false;
    if (containing >= 0 && f.nodes[containing].kind == vpiSrcSvTypedef &&
        ::any_cast<const UHDM::typespec*>(o) != nullptr) {
      std::string_view name = o->VpiName();
      if (size_t p = name.rfind("::"); p != std::string_view::npos)
        name.remove_prefix(p + 2);
      typedefOf = !name.empty() && name == f.nodes[containing].name;
    }
    // A VHDL constant folded from an expression (`Width - 1` in a slice's
    // bounds) has no node of its own: it is linked to each reference it was
    // folded from, as a SystemVerilog constant folded from a parameter is
    // linked to that parameter's reference.
    if (exact < 0 && containing >= 0 && f.language == Language::VHDL &&
        o->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmconstant && !inMacro &&
        !inDefinition) {
      bool linked = false;
      for (size_t j = static_cast<size_t>(containing) + 1;
           j < f.nodes.size() && f.nodes[j].start < end; ++j) {
        const Node& n = f.nodes[j];
        if (n.kind != vpiSrcReference || n.start < start || n.end > end)
          continue;
        UHDM::source_link* rl = s.MakeSource_link();
        if (!rl->Linked_object(const_cast<UHDM::any*>(o))) {
          s.Erase(rl);
          break;
        }
        rl->VpiParent(view);
        rl->Source_node(uNodes[fi][j]);
        rl->VpiOriginKind(isElaborated ? vpiOriginShared : vpiOriginExact);
        rl->VpiLinkRole(vpiRoleExpression);
        if (isElaborated) rl->VpiInstancePath(instancePath(o));
        links->push_back(rl);
        linked = true;
      }
      if (linked) continue;
    }
    int32_t origin = 0;
    int32_t k = -1;
    if (exact >= 0) {
      k = exact;
      origin = isElaborated ? vpiOriginShared : vpiOriginExact;
    } else if (containing >= 0 &&
               (linkContaining(o) || inDefinition || typedefOf)) {
      k = containing;
      origin = vpiOriginContaining;
    } else {
      continue;
    }
    // An instance is its own instance text: located at its whole
    // instantiation (or at the statement that holds it), it is the
    // instance node of its name there.
    if (isInstanceObject(o)) {
      const bool vhdl = f.language == Language::VHDL;
      auto named = [&](const Node& n) {
        return (n.kind == vpiSrcSvInstance || n.kind == vpiSrcVhdlInstance) &&
               sameName(n.name, o->VpiName(), vhdl);
      };
      int32_t inst = named(f.nodes[k]) ? k : -1;
      for (int32_t j = k + 1;
           inst < 0 && j < static_cast<int32_t>(f.nodes.size()) &&
           f.nodes[j].start < f.nodes[k].end;
           ++j)
        if (parents[fi][j] == k && named(f.nodes[j])) inst = j;
      if (inst >= 0) {
        k = inst;
        origin = isElaborated ? vpiOriginShared : vpiOriginExact;
      }
    }
    if (inMacro || inDefinition) origin = vpiOriginMacro;
    if (uFiles[fi]->VpiSynthetic()) origin = vpiOriginSynthetic;
    UHDM::source_link* l = s.MakeSource_link();
    if (!l->Linked_object(const_cast<UHDM::any*>(o))) {
      s.Erase(l);
      continue;
    }
    l->VpiParent(view);
    l->Source_node(uNodes[fi][k]);
    l->VpiOriginKind(origin);
    const bool designUnit =
        !isElaborated && (f.nodes[k].kind < vpiSrcSvInstantiation ||
                          (f.nodes[k].kind >= vpiSrcVhdlEntity &&
                           f.nodes[k].kind <= vpiSrcVhdlContext));
    l->VpiLinkRole(f.nodes[k].kind == vpiSrcSvTypedef &&
                           ::any_cast<const UHDM::typespec*>(o) != nullptr
                       ? vpiRoleDeclaration
                       : roleOf(o, designUnit));
    if (isElaborated) l->VpiInstancePath(instancePath(o));
    links->push_back(l);
    // A VHDL subprogram is located at its body; the declaration of the same
    // specification (a package's, for a package body's subprogram) is its
    // text too.
    if (f.language == Language::VHDL &&
        f.nodes[k].kind == vpiSrcVhdlSubprogram &&
        (o->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmfunction ||
         o->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmtask)) {
      const std::string body =
          vhdlCanonical(std::string_view(f.bytes.data() + f.nodes[k].start,
                                         f.nodes[k].end - f.nodes[k].start));
      for (size_t j = 0; j < f.nodes.size(); ++j) {
        const Node& n = f.nodes[j];
        if (static_cast<int32_t>(j) == k || n.kind != vpiSrcVhdlSubprogram ||
            n.end <= n.start || f.bytes[n.end - 1] != ';' ||
            !sameName(n.name, o->VpiName(), true))
          continue;
        // `spec;` declares the body `spec is ...`.
        const std::string spec = vhdlCanonical(
            std::string_view(f.bytes.data() + n.start, n.end - n.start - 1));
        if (body.compare(0, spec.size(), spec) != 0 ||
            body.compare(spec.size(), 2, "is") != 0)
          continue;
        UHDM::source_link* dl = s.MakeSource_link();
        dl->Linked_object(const_cast<UHDM::any*>(o));
        dl->VpiParent(view);
        dl->Source_node(uNodes[fi][j]);
        dl->VpiOriginKind(origin);
        dl->VpiLinkRole(vpiRoleDeclaration);
        if (isElaborated) dl->VpiInstancePath(instancePath(o));
        links->push_back(dl);
      }
    }
  }
  d->Source_view(view);
}

}  // namespace SURELOG
