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
 * File:   VhdlParseFile.cpp
 */

#include "Surelog/SourceCompile/VhdlParseFile.h"

#include <antlr4-runtime.h>
#include <parser/VhdlLexer.h>
#include <parser/VhdlParser.h>

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <string>

#include "Surelog/Common/FileSystem.h"
#include "Surelog/Common/SymbolId.h"
#include "Surelog/ErrorReporting/Error.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/ErrorReporting/Location.h"
#include "Surelog/SourceCompile/SymbolTable.h"

namespace SURELOG {

namespace {
class VhdlErrorListener final : public antlr4::BaseErrorListener {
 public:
  explicit VhdlErrorListener(VhdlParseFile* file) : m_file(file) {}
  void syntaxError(antlr4::Recognizer* recognizer,
                   antlr4::Token* offendingSymbol, size_t line,
                   size_t charPositionInLine, const std::string& msg,
                   std::exception_ptr e) final {
    m_file->incrementSyntaxErrors();
    SymbolId msgId = m_file->getSymbolTable()->registerSymbol(msg);
    // Columns as AntlrParserErrorListener reports them for SystemVerilog.
    Location loc(m_file->getFileId(), static_cast<uint32_t>(line),
                 static_cast<uint16_t>(charPositionInLine), msgId);
    Error err(ErrorDefinition::PA_SYNTAX_ERROR, loc);
    m_file->getErrorContainer()->addError(err);
  }

 private:
  VhdlParseFile* const m_file;
};

bool isValidUtf8(const std::string& s) {
  size_t i = 0;
  const size_t n = s.size();
  while (i < n) {
    const unsigned char c = static_cast<unsigned char>(s[i]);
    size_t len = 0;
    if (c < 0x80) {
      len = 1;
    } else if ((c >> 5) == 0x6) {
      len = 2;
    } else if ((c >> 4) == 0xE) {
      len = 3;
    } else if ((c >> 3) == 0x1E) {
      len = 4;
    } else {
      return false;
    }
    if (i + len > n) return false;
    for (size_t k = 1; k < len; ++k) {
      if ((static_cast<unsigned char>(s[i + k]) >> 6) != 0x2) return false;
    }
    i += len;
  }
  return true;
}
}  // namespace

VhdlParseFile::VhdlParseFile(PathId fileId, SymbolTable* symbolTable,
                             ErrorContainer* errors)
    : m_fileId(fileId), m_symbolTable(symbolTable), m_errors(errors) {}

VhdlParseFile::~VhdlParseFile() = default;

std::string VhdlParseFile::toUtf8(const std::string& text) {
  if (isValidUtf8(text)) return text;
  std::string out;
  out.reserve(text.size() + text.size() / 8);
  for (const char ch : text) {
    const unsigned char c = static_cast<unsigned char>(ch);
    if (c < 0x80) {
      out.push_back(ch);
    } else {
      out.push_back(static_cast<char>(0xC0 | (c >> 6)));
      out.push_back(static_cast<char>(0x80 | (c & 0x3F)));
    }
  }
  return out;
}

bool VhdlParseFile::parse() {
  FileSystem* const fileSystem = FileSystem::getInstance();
  std::string content;
  if (!fileSystem->readContent(m_fileId, content)) {
    Location loc(m_fileId);
    Error err(ErrorDefinition::PA_CANNOT_OPEN_FILE, loc);
    m_errors->addError(err);
    return false;
  }

  VhdlErrorListener errorListener(this);
  m_input = std::make_unique<antlr4::ANTLRInputStream>(toUtf8(content));
  m_lexer = std::make_unique<VhdlLexer>(m_input.get());
  m_lexer->removeErrorListeners();
  m_lexer->addErrorListener(&errorListener);
  m_tokens = std::make_unique<antlr4::CommonTokenStream>(m_lexer.get());
  m_parser = std::make_unique<VhdlParser>(m_tokens.get());
  m_parser->removeErrorListeners();
  m_parser->addErrorListener(&errorListener);
  m_tree = m_parser->design_file();
  // The listener lives on this stack frame.
  m_lexer->removeErrorListeners();
  m_parser->removeErrorListeners();
  return m_syntaxErrors == 0;
}

std::vector<std::string> VhdlParseFile::entityNames() const {
  std::vector<std::string> names;
  auto* df = dynamic_cast<VhdlParser::Design_fileContext*>(m_tree);
  if (df == nullptr) return names;
  for (VhdlParser::Design_unitContext* du : df->design_unit()) {
    VhdlParser::Primary_unitContext* pu = du->library_unit()->primary_unit();
    if (pu == nullptr || pu->entity_declaration() == nullptr) continue;
    std::string name = pu->entity_declaration()->identifier(0)->getText();
    if (name.empty() || name[0] != '\\')
      std::transform(name.begin(), name.end(), name.begin(),
                     [](unsigned char c) { return std::tolower(c); });
    names.push_back(name);
  }
  return names;
}

}  // namespace SURELOG
