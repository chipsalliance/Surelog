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
 * File:   VhdlParseFile.h
 *
 * Parses one VHDL (IEEE 1076-2019) design file with grammar/VhdlParser.g4.
 * VHDL has no preprocessor in the SystemVerilog sense, so a VHDL file
 * bypasses PreprocessFile and ParseFile entirely.
 */

#ifndef SURELOG_VHDLPARSEFILE_H
#define SURELOG_VHDLPARSEFILE_H
#pragma once

#include <Surelog/Common/PathId.h>

#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <vector>

namespace antlr4 {
class ANTLRInputStream;
class CommonTokenStream;
namespace tree {
class ParseTree;
}
}  // namespace antlr4

namespace SURELOG {

class ErrorContainer;
class SymbolTable;
class VhdlLexer;
class VhdlParser;

class VhdlParseFile final {
 public:
  VhdlParseFile(PathId fileId, SymbolTable* symbolTable,
                ErrorContainer* errors);
  ~VhdlParseFile();

  // Reads, lexes and parses the file; syntax errors are reported to the
  // error container as PA_SYNTAX_ERROR.  Returns false if the file cannot be
  // read or does not parse.
  bool parse();

  // The VHDL source character set is ISO/IEC 8859-1 (LRM 15.2), and the IEEE
  // library sources themselves carry 8859-1 bytes.  ANTLR reads UTF-8, so
  // text that is not valid UTF-8 is converted from 8859-1.
  static std::string toUtf8(const std::string& text);

  // Conditional analysis (VHDL-2019, LRM 24.2): `if / `elsif / `else / `end
  // select the text that is analyzed.  The text left out, and the directive
  // lines themselves, are blanked, so that every line keeps its number.
  static std::string applyToolDirectives(const std::string& text);

  PathId getFileId() const { return m_fileId; }
  SymbolTable* getSymbolTable() const { return m_symbolTable; }
  ErrorContainer* getErrorContainer() const { return m_errors; }
  uint32_t getSyntaxErrorCount() const { return m_syntaxErrors; }
  void incrementSyntaxErrors() { ++m_syntaxErrors; }

  // The library the file's design units are analyzed into (LRM 13.2): the
  // library of the file in the -map library mapping, `work` by default.
  const std::string& getLibrary() const { return m_library; }
  void setLibrary(std::string_view library) { m_library = library; }

  // The (lowercase) names of the entities the file declares.
  std::vector<std::string> entityNames() const;

  // The parse tree, owned by the parser; nullptr before parse().
  antlr4::tree::ParseTree* getTree() const { return m_tree; }

 private:
  const PathId m_fileId;
  SymbolTable* const m_symbolTable;
  ErrorContainer* const m_errors;
  uint32_t m_syntaxErrors = 0;
  std::string m_library = "work";

  std::unique_ptr<antlr4::ANTLRInputStream> m_input;
  std::unique_ptr<VhdlLexer> m_lexer;
  std::unique_ptr<antlr4::CommonTokenStream> m_tokens;
  std::unique_ptr<VhdlParser> m_parser;
  antlr4::tree::ParseTree* m_tree = nullptr;
};

}  // namespace SURELOG

#endif /* SURELOG_VHDLPARSEFILE_H */
