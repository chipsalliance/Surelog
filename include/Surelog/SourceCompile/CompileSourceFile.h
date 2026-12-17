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
 * File:   CompileSourceFile.h
 * Author: alain
 *
 * Created on February 20, 2017, 9:54 PM
 */

#ifndef SURELOG_COMPILESOURCEFILE_H
#define SURELOG_COMPILESOURCEFILE_H
#pragma once

#include <Surelog/Common/PathId.h>
#include <Surelog/Common/SymbolId.h>
#include <Surelog/SourceCompile/PreprocessFile.h>

#include <cstdint>
#include <map>
#include <string>
#include <string_view>
#include <vector>

#ifdef SURELOG_WITH_PYTHON
struct _ts;
using PyThreadState = struct _ts;
#endif

namespace SURELOG {

class AnalyzeFile;
class CommandLineParser;
class CompilationUnit;
class Compiler;
class ErrorContainer;
class Library;
class ParseFile;
class PreprocessFile;
class PythonListen;
class SymbolTable;

class CompileSourceFile final {
 public:
  friend PreprocessFile;
  enum Action { Preprocess, PostPreprocess, Parse, PythonAPI };

  CompileSourceFile(PathId fileId, CommandLineParser* clp,
                    ErrorContainer* errors, Compiler* compiler,
                    SymbolTable* symbols, CompilationUnit* comp_unit,
                    Library* library, std::string_view = "");

  // Chunk File:
  CompileSourceFile(CompileSourceFile* parent, PathId ppResultFileId,
                    uint32_t lineOffset);

  bool compile(Action action);
  CompileSourceFile(const CompileSourceFile& orig);
  virtual ~CompileSourceFile();
  Compiler* getCompiler() const { return m_compiler; }
  ErrorContainer* getErrorContainer() const { return m_errors; }
  CommandLineParser* getCommandLineParser() const {
    return m_commandLineParser;
  }
  SymbolTable* getSymbolTable() const { return m_symbolTable; }
  Library* getLibrary() const { return m_library; }
  void registerPP(PreprocessFile* pp) { m_ppIncludeVec.push_back(pp); }
  bool initParser();
  void setParser(ParseFile* pf) { m_parser = pf; }

  const std::map<SymbolId, PreprocessFile::AntlrParserHandler*,
                 SymbolIdLessThanComparer>&
  getPpAntlrHandlerMap() const {
    return m_antlrPpMacroMap;
  }
  void registerAntlrPpHandlerForId(SymbolId id,
                                   PreprocessFile::AntlrParserHandler* pp);
  void registerAntlrPpHandlerForId(PathId id,
                                   PreprocessFile::AntlrParserHandler* pp);
  PreprocessFile::AntlrParserHandler* getAntlrPpHandlerForId(SymbolId);
  PreprocessFile::AntlrParserHandler* getAntlrPpHandlerForId(PathId);

#ifdef SURELOG_WITH_PYTHON
  void setPythonInterp(PyThreadState* interpState);
  void shutdownPythonInterp();
  PyThreadState* getPythonInterp() { return m_interpState; }
#endif

  void setSymbolTable(SymbolTable* symbols);
  void setErrorContainer(ErrorContainer* errors) { m_errors = errors; }

  // Get size of job approximated by size of file to process.
  uint64_t getJobSize(Action action) const;

  PathId getFileId() const { return m_fileId; }
  // -link: this file was preprocessed and parsed by a -sepcomp step, and is
  // restored from that step's caches.  Not the SystemVerilog source -link
  // generates itself for the modules VHDL instantiates (vhdl_sv_bind.sv):
  // no step ever saw it (#4618).
  bool restoredFromStep() const;
  // -link -sourceview preprocesses a restored file again, to record its
  // source view, with the defines and include directories of its step
  // (#4615).
  bool preprocessedAgain() const;
  // The defines and include directories this file is preprocessed with:
  // its step's under -link, else the command line's.
  const std::map<SymbolId, std::string, SymbolIdLessThanComparer>&
  getDefineList() const;
  const PathIdVector& getIncludePaths() const;
  PathId getPpOutputFileId() const { return m_ppResultFileId; }

  void setFileAnalyzer(AnalyzeFile* analyzer) { m_fileAnalyzer = analyzer; }
  AnalyzeFile* getFileAnalyzer() const { return m_fileAnalyzer; }

  ParseFile* getParser() const { return m_parser; }
  PreprocessFile* getPreprocessor() const { return m_pp; }

 private:
  bool preprocess_();
  bool postPreprocess_();

  bool parse_();

  bool pythonAPI_();

  PathId m_fileId;
  CommandLineParser* m_commandLineParser = nullptr;
  ErrorContainer* m_errors = nullptr;
  Compiler* m_compiler = nullptr;
  PreprocessFile* m_pp = nullptr;
  SymbolTable* m_symbolTable = nullptr;
  std::vector<PreprocessFile*> m_ppIncludeVec;
  ParseFile* m_parser = nullptr;
  CompilationUnit* m_compilationUnit = nullptr;
  Action m_action = Action::Preprocess;
  PathId m_ppResultFileId;
  std::map<SymbolId, PreprocessFile::AntlrParserHandler*,
           SymbolIdLessThanComparer>
      m_antlrPpMacroMap;  // Preprocessor Antlr Handlers (One per macro)
  std::map<PathId, PreprocessFile::AntlrParserHandler*, PathIdLessThanComparer>
      m_antlrPpFileMap;  // Preprocessor Antlr Handlers (One per included file)
#ifdef SURELOG_WITH_PYTHON
  PyThreadState* m_interpState = nullptr;
  PythonListen* m_pythonListener = nullptr;
#endif
  AnalyzeFile* m_fileAnalyzer = nullptr;
  Library* m_library = nullptr;
  std::string m_text;  // unit test
};

};  // namespace SURELOG

#endif /* SURELOG_COMPILESOURCEFILE_H */
