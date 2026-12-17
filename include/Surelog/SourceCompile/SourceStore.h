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
 * File:   SourceStore.h
 *
 * The source view (-sourceview): the original bytes of every file the
 * compiler reads, the source records found in them, and, once the design is
 * written, links from those records to the UHDM objects.  Nothing here
 * exists, and nothing is computed, without -sourceview.  See UHDM's
 * docs/source_view.md for the model.
 */

#ifndef SURELOG_SOURCESTORE_H
#define SURELOG_SOURCESTORE_H
#pragma once

#include <Surelog/Common/PathId.h>

#include <cstdint>
#include <map>
#include <mutex>
#include <string>
#include <string_view>
#include <vector>

namespace antlr4 {
class ParserRuleContext;
namespace tree {
class ParseTree;
}
}  // namespace antlr4

namespace UHDM {
class Serializer;
class design;
}  // namespace UHDM

namespace SURELOG {

class CommandLineParser;
class Design;
class FileContent;
class SymbolTable;

class SourceStore final {
 public:
  // The version of the records written into UHDM (source_view).
  static constexpr uint32_t kFormatVersion = 1;

  enum class Language : int32_t { SV = 0, VHDL = 1, SVHeader = 2 };

  struct Node {
    int32_t kind = 0;    // vpiSrc* (uhdm_vpi_user.h)
    std::string name;    // as written
    uint32_t start = 0;  // [start, end) bytes
    uint32_t end = 0;
  };
  struct Region {
    int32_t kind = 0;
    std::string name;
    uint32_t start = 0;
    uint32_t end = 0;
    std::string predicate;
    bool selected = false;
    uint32_t group = 0;
    int32_t occurrence = -1;  // include occurrence of the pass, -1: own pass
  };
  struct Occurrence {
    int32_t kind = 0;  // vpiSrcInclude / vpiSrcMacroExpansion
    std::string name;
    int32_t file = -1;  // where the directive / invocation is written
    uint32_t start = 0;
    uint32_t end = 0;
    PathId target;  // an include's file
    // The enclosing include occurrence; for a macro call written in the
    // arguments of another, that call.
    int32_t parent = -1;
    // A macro expansion: the length of the text it expands to, when that
    // text is on one line (columns after it on its line count it).
    int64_t expandedLength = -1;
  };
  struct Expansion {
    uint32_t start, end, length;
  };
  struct File {
    PathId id;
    std::string bytes;
    Language language = Language::SV;
    std::string library;
    uint32_t order = 0;
    bool utf8 = true;      // the bytes are valid UTF-8
    int32_t encoding = 0;  // vpiEncoding*
    std::vector<uint32_t> lineStarts;
    std::vector<uint32_t> ppMap;  // offset of each non-CR byte (SV)
    std::vector<Node> nodes;
    std::vector<Region> regions;
    // The one-line macro expansions of each line (SystemVerilog).
    std::map<uint32_t, std::vector<Expansion>> lineExpansions;
  };
  // One line of a VHDL file the conditional analysis (LRM 24.2) left out or
  // read as a directive, in bytes of the analyzed text.
  struct VhdlDirectiveLine {
    uint32_t start = 0;
    uint32_t end = 0;
    bool directive = false;
    std::string keyword;  // if / elsif / else / end / warning / error / ...
    std::string condition;
    bool activeAfter = false;
  };

  explicit SourceStore(const CommandLineParser* clp) : m_clp(clp) {}
  SourceStore(const SourceStore&) = delete;
  SourceStore& operator=(const SourceStore&) = delete;

  // Reads the file's bytes once; returns its index (-1 if unreadable).
  int32_t addFile(PathId id, Language language, std::string_view library);
  // The caller read the file already.
  int32_t addFile(PathId id, Language language, std::string_view library,
                  std::string_view bytes);

  // --- SystemVerilog preprocessor --------------------------------------
  // The preprocessor reads a file without its CR bytes: the byte offset of
  // the character at `index` of that text.
  uint32_t ppOffset(int32_t file, size_t index) const;
  int32_t addOccurrence(const Occurrence& o);
  // [start, end) of `file` without the white space at both ends.
  void trimSpan(int32_t file, uint32_t& start, uint32_t& end) const;
  // [start, end) of `file` was rewritten to `length` columns of its line.
  void addColumnAdjustment(int32_t file, uint32_t start, uint32_t end,
                           uint32_t length);
  void addRegions(int32_t file, std::vector<Region>&& regions);
  uint32_t newGroup();

  // --- VHDL ------------------------------------------------------------
  // `analyzed` is the text the lexer read (UTF-8; the conditional analysis
  // and translate_off blank it byte for byte); `unfiltered` the same before
  // translate_off filtering.
  void recordVhdl(int32_t file, antlr4::tree::ParseTree* tree,
                  const std::string& analyzed, const std::string& unfiltered,
                  const std::vector<VhdlDirectiveLine>& directives);

  // --- After elaboration -------------------------------------------------
  // The SystemVerilog syntax nodes of the parsed files.
  void recordSvParse(Design* design);
  // Builds the UHDM source view of `d`, links included.  `synthetic` is a
  // file the compiler generated.
  void writeUhdm(UHDM::Serializer& s, UHDM::design* d, SymbolTable* symbols,
                 PathId synthetic);

 private:
  int32_t addFileLocked(PathId id, Language language, std::string_view library,
                        std::string_view bytes);
  int32_t fileIndexLocked(PathId id) const;
  // The byte offset of a UHDM location: 1-based line, 1-based column (bytes
  // without CR for SystemVerilog, code points for VHDL); clamped to the line.
  // A SystemVerilog column after a macro expansion on its line counts the
  // expanded text: a position inside an expansion is its start (`isEnd`:
  // its end).
  uint32_t offsetLocked(const File& f, uint32_t line, uint32_t column,
                        bool isEnd = false) const;
  void indexExpansionsLocked();
  void recordSvFileContent(const FileContent* fC);

  const CommandLineParser* const m_clp;
  mutable std::mutex m_mutex;
  std::vector<File> m_files;
  std::map<PathId, int32_t, PathIdLessThanComparer> m_index;
  std::vector<Occurrence> m_occurrences;
  // Text the preprocessor rewrote in place on one line (an escaped
  // identifier): its parse columns count the rewritten text.
  struct Adjustment {
    int32_t file;
    Expansion expansion;
  };
  std::vector<Adjustment> m_adjustments;
  uint32_t m_groups = 0;
};

// One preprocessing pass of a SystemVerilog file (each include of a file is
// a pass of its own), run by the preprocessor's listener.
class SourcePpPass final {
 public:
  SourcePpPass(SourceStore* store, int32_t file, int32_t occurrence)
      : m_store(store), m_file(file), m_occurrence(occurrence) {}
  int32_t occurrence() const { return m_occurrence; }
  // `ifdef / `ifndef open a group, `elsif / `else add an arm, `endif closes
  // it.  `activeAfter`: whether the text that follows is read.
  enum class Cond { Open, Next, Close };
  void conditional(Cond what, antlr4::ParserRuleContext* ctx, bool activeAfter);
  // A macro invocation of the pass and the text it expanded to.
  void expansion(antlr4::ParserRuleContext* ctx, std::string_view text);
  // An escaped identifier (`\a+b `) the preprocessor rewrote to
  // `appended` characters on the same line.
  void escaped(antlr4::ParserRuleContext* ctx, size_t appended);
  // A `translate_off` (off) or `translate_on` pragma comment the
  // preprocessor filters by: the text between them is a filtered region.
  void translate(antlr4::ParserRuleContext* ctx, bool off);
  // An `include read: the occurrence the included file's pass runs under.
  int32_t include(antlr4::ParserRuleContext* ctx, std::string_view name,
                  PathId target);
  // After the walk: the other directives, the macro definitions and the
  // macro expansions of the pass.
  void finish(antlr4::tree::ParseTree* tree,
              const std::vector<std::string>& ruleNames);

 private:
  struct Arm {
    uint32_t start, end;
    bool selected;
    std::string keyword, predicate;
  };
  struct Group {
    uint32_t id;
    std::vector<Arm> arms;
  };
  void span(antlr4::ParserRuleContext* ctx, uint32_t& start,
            uint32_t& end) const;
  bool inactive(uint32_t offset) const;
  // A macro call and the calls in its arguments, nested in it.
  void macroInstance(antlr4::ParserRuleContext* ctx, int32_t parent,
                     bool outermost);
  void walk(antlr4::tree::ParseTree* t,
            const std::vector<std::string>& ruleNames);
  SourceStore* const m_store;
  const int32_t m_file;
  const int32_t m_occurrence;
  std::vector<Group> m_open;
  std::vector<SourceStore::Region> m_regions;
  std::map<uint32_t, int64_t> m_expanded;  // start -> one-line length
  int64_t m_translateOff = -1;  // where the open translate_off text starts
};

}  // namespace SURELOG

#endif /* SURELOG_SOURCESTORE_H */
