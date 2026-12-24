/*
 Copyright 2019 Alain Dargelas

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
 * File:   SV3_1aTreeShapeHelper.cpp
 * Author: alain
 *
 * Created on June 25, 2017, 2:51 PM
 */

#include "Surelog/SourceCompile/SV3_1aTreeShapeHelper.h"

#include <antlr4-runtime.h>
#include <parser/SV3_1aParser.h>

#include <cstdint>
#include <cstdlib>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "Surelog/CommandLine/CommandLineParser.h"
#include "Surelog/Common/NodeId.h"
#include "Surelog/Common/SymbolId.h"
#include "Surelog/Design/DesignElement.h"
#include "Surelog/Design/FileContent.h"
#include "Surelog/ErrorReporting/Error.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/ErrorReporting/Location.h"
#include "Surelog/Library/Library.h"
#include "Surelog/SourceCompile/CommonListenerHelper.h"
#include "Surelog/SourceCompile/CompilationUnit.h"
#include "Surelog/SourceCompile/CompileSourceFile.h"
#include "Surelog/SourceCompile/ParseFile.h"
#include "Surelog/SourceCompile/SymbolTable.h"
#include "Surelog/SourceCompile/VObjectTypes.h"
#include "Surelog/Utils/ParseUtils.h"
#include "Surelog/Utils/StringUtils.h"

namespace SURELOG {

SV3_1aTreeShapeHelper::SV3_1aTreeShapeHelper(ParseFile* pf,
                                             antlr4::CommonTokenStream* tokens,

                                             uint32_t lineOffset)
    : CommonListenerHelper(nullptr, tokens),
      m_pf(pf),
      m_currentElement(nullptr),
      m_lineOffset(lineOffset) {
  if (pf->getCompileSourceFile()) {
    m_ppOutputFileLocation = pf->getCompileSourceFile()
                                 ->getCommandLineParser()
                                 ->usePPOutputFileLocation();
  } else {
    m_ppOutputFileLocation = false;
  }
}

SV3_1aTreeShapeHelper::SV3_1aTreeShapeHelper(ParseLibraryDef* pf,
                                             antlr4::CommonTokenStream* tokens)
    : CommonListenerHelper(nullptr, tokens),
      m_pf(nullptr),
      m_currentElement(nullptr),
      m_lineOffset(0),
      m_ppOutputFileLocation(false) {}

void SV3_1aTreeShapeHelper::logError(ErrorDefinition::ErrorType error,
                                     antlr4::ParserRuleContext* ctx,
                                     std::string_view object,
                                     bool printColumn) {
  ParseUtils::LineColumn lineCol = ParseUtils::getLineColumn(m_tokens, ctx);

  Location loc(
      m_pf->getFileId(lineCol.first /*+ m_lineOffset*/),
      m_pf->getLineNb(lineCol.first /*+ m_lineOffset*/),
      printColumn ? lineCol.second : 0,
      m_pf->getCompileSourceFile()->getSymbolTable()->registerSymbol(object));
  Error err(error, loc);
  m_pf->addError(err);
}

void SV3_1aTreeShapeHelper::logError(ErrorDefinition::ErrorType error,
                                     Location& loc, bool showDuplicates) {
  Error err(error, loc);
  m_pf->getCompileSourceFile()->getErrorContainer()->addError(err,
                                                              showDuplicates);
}

void SV3_1aTreeShapeHelper::logError(ErrorDefinition::ErrorType error,
                                     Location& loc, Location& extraLoc,
                                     bool showDuplicates) {
  std::vector<Location> extras;
  extras.push_back(extraLoc);
  Error err(error, loc, &extras);
  m_pf->getCompileSourceFile()->getErrorContainer()->addError(err,
                                                              showDuplicates);
}

NodeId SV3_1aTreeShapeHelper::generateDesignElemId() {
  return m_pf->getCompilationUnit()->generateUniqueDesignElemId();
}

NodeId SV3_1aTreeShapeHelper::generateNodeId() {
  return m_pf->getCompilationUnit()->generateUniqueNodeId();
}

SymbolId SV3_1aTreeShapeHelper::registerSymbol(std::string_view symbol) {
  return m_pf->getSymbolTable()->registerSymbol(symbol);
}

void SV3_1aTreeShapeHelper::addNestedDesignElement(
    antlr4::ParserRuleContext* ctx, std::string_view name,
    DesignElement::ElemType elemtype, VObjectType objtype) {
  auto [fileId, line, column, endLine, endColumn] = getFileLine(ctx, nullptr);
  const std::string design_element =
      StrCat(m_pf->getLibrary()->getName(), "@", name);
  DesignElement* elem = new DesignElement(
      registerSymbol(name), fileId, elemtype, generateDesignElemId(), line,
      column, endLine, endColumn, InvalidNodeId);
  elem->m_context = ctx;
  elem->m_timeInfo = m_pf->getCompilationUnit()->getTimeInfo(fileId, line);
  elem->m_defaultNetType =
      m_pf->getCompilationUnit()->getDefaultNetType(fileId, line);
  if (!m_nestedElements.empty()) {
    elem->m_timeInfo = m_nestedElements.top()->m_timeInfo;
    elem->m_parent = m_nestedElements.top()->m_uniqueId;
  }
  m_fileContent->addDesignElement(design_element, elem);
  m_currentElement = m_fileContent->getDesignElements().back();
  m_nestedElements.push(m_currentElement);
}

void SV3_1aTreeShapeHelper::addDesignElement(antlr4::ParserRuleContext* ctx,
                                             std::string_view name,
                                             DesignElement::ElemType elemtype,
                                             VObjectType objtype) {
  auto [fileId, line, column, endLine, endColumn] = getFileLine(ctx, nullptr);
  const std::string design_element =
      StrCat(m_pf->getLibrary()->getName(), "@", name);
  DesignElement* elem = new DesignElement(
      registerSymbol(name), fileId, elemtype, generateDesignElemId(), line,
      column, endLine, endColumn, InvalidNodeId);
  elem->m_context = ctx;
  elem->m_timeInfo =
      m_pf->getCompilationUnit()->getTimeInfo(m_pf->getFileId(line), line);
  elem->m_defaultNetType =
      m_pf->getCompilationUnit()->getDefaultNetType(fileId, line);
  m_fileContent->addDesignElement(design_element, elem);
  m_currentElement = m_fileContent->getDesignElements().back();
}

std::tuple<PathId, uint32_t, uint32_t, uint32_t, uint32_t>
SV3_1aTreeShapeHelper::getFileLine(antlr4::ParserRuleContext* ctx,
                                   antlr4::Token* token) const {
  ParseUtils::LineColumn lineCol =
      (token == nullptr) ? ParseUtils::getLineColumn(m_tokens, ctx)
                         : ParseUtils::getLineColumn(token);
  ParseUtils::LineColumn endLineCol =
      (token == nullptr) ? ParseUtils::getEndLineColumn(m_tokens, ctx)
                         : ParseUtils::getEndLineColumn(token);
  uint32_t line = 0;
  uint32_t column = 0;
  uint32_t endLine = 0;
  uint32_t endColumn = 0;
  PathId fileId;
  if (m_ppOutputFileLocation || !m_pf->getPpFileId()) {
    fileId = m_pf->getFileId(0);
    line = lineCol.first;
    column = lineCol.second;
    endLine = endLineCol.first;
    endColumn = endLineCol.second;
  } else {
    fileId = m_pf->getFileId(lineCol.first + m_lineOffset);
    line = m_pf->getLineNb(lineCol.first + m_lineOffset);
    column = lineCol.second;
    // A node that an `include ends in (the include of a module's end, or
    // of the end of a statement) ends, in the file it starts in, with its
    // last token there (#3239): its span is in that one file.
    if (token == nullptr && ctx != nullptr &&
        m_pf->getFileId(endLineCol.first + m_lineOffset) != fileId) {
      const antlr4::misc::Interval interval = ctx->getSourceInterval();
      for (int64_t i = interval.b; i >= 0 && i >= interval.a; --i) {
        antlr4::Token* t = m_tokens->get(static_cast<size_t>(i));
        if (t->getChannel() != antlr4::Token::DEFAULT_CHANNEL) continue;
        const ParseUtils::LineColumn end = ParseUtils::getEndLineColumn(t);
        if (m_pf->getFileId(end.first + m_lineOffset) != fileId) continue;
        endLineCol = end;
        break;
      }
    }
    endLine = m_pf->getLineNb(endLineCol.first + m_lineOffset);
    endColumn = endLineCol.second;
    // Columns on the first line of an indented `include's file.
    const uint32_t shift = m_pf->getColumnShift(lineCol.first + m_lineOffset);
    if (shift && column > shift) column -= shift;
    const uint32_t endShift =
        m_pf->getColumnShift(endLineCol.first + m_lineOffset);
    if (endShift && endColumn > endShift) endColumn -= endShift;
  }
  return std::make_tuple(fileId, line, column, endLine, endColumn);
}

std::pair<double, TimeInfo::Unit> SV3_1aTreeShapeHelper::getTimeValue(
    SV3_1aParser::Time_literalContext* ctx) {
  double actual_value = 0;
  TimeInfo::Unit unit = TimeInfo::Unit::Second;
  if (ctx->Integral_number())
    actual_value = atoi(ctx->Integral_number()->getText().c_str());
  if (ctx->Real_number())
    actual_value = atoi(ctx->Real_number()->getText().c_str());
  unit = TimeInfo::unitFromString(ctx->time_unit()->getText());

  return std::make_pair(actual_value, unit);
}
}  // namespace SURELOG
