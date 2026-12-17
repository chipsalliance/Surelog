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
 * File:   CompileModule.h
 * Author: alain
 *
 * Created on March 22, 2018, 9:43 PM
 */

#ifndef SURELOG_COMPILEMODULE_H
#define SURELOG_COMPILEMODULE_H
#pragma once

#include <Surelog/DesignCompile/CompileHelper.h>

#include <cstdint>
#include <functional>
#include <set>
#include <string>

// UHDM
#include <uhdm/containers.h>

namespace SURELOG {

class CompileDesign;
class Design;
class ErrorContainer;
class ModuleDefinition;
class SymbolTable;
class ValuedComponentI;

struct FunctorCompileModule {
  FunctorCompileModule(CompileDesign* compiler, ModuleDefinition* mdl,
                       Design* design, SymbolTable* symbols,
                       ErrorContainer* errors,
                       ValuedComponentI* instance = nullptr)
      : m_compileDesign(compiler),
        m_module(mdl),
        m_design(design),
        m_symbols(symbols),
        m_errors(errors),
        m_instance(instance) {}
  int32_t operator()() const;

 private:
  CompileDesign* const m_compileDesign;
  ModuleDefinition* const m_module;
  Design* const m_design;
  SymbolTable* const m_symbols;
  ErrorContainer* const m_errors;
  ValuedComponentI* const m_instance;
};

class CompileModule final {
 public:
  CompileModule(CompileDesign* compiler, ModuleDefinition* mdl, Design* design,
                SymbolTable* symbols, ErrorContainer* errors,
                ValuedComponentI* instance = nullptr)
      : m_compileDesign(compiler),
        m_module(mdl),
        m_design(design),
        m_symbols(symbols),
        m_errors(errors),
        m_instance(instance) {
    m_helper.seterrorReporting(errors, symbols);
  }
  CompileModule(const CompileModule&) = delete;

  bool compile();

 private:
  enum CollectType { FUNCTION, DEFINITION, GENERATE_REGIONS, OTHER };
  bool collectModuleObjects_(CollectType collectType);
  // The ref_modules / module_arrays of an instantiation statement.
  void addInstantiation_(const FileContent* fC, NodeId id);
  bool checkModule_();
  void importUnitScopeSignals_();
  void checkDuplicateSignals_();
  void checkPortNetConsistency_();
  void checkNonAnsiPortRedeclaration_();
  // LRM 6.20.5: a specparam may not appear in a parameter value or any
  // other general constant expression (only in specify blocks and delays).
  void checkSpecparamUse_(const FileContent* fC, NodeId expr);
  std::set<std::string, std::less<>> m_specparams;
  // LRM 27.4: nested generate loops cannot share a genvar.
  void checkGenvarLoops_();
  // $unit signals importUnitScopeSignals_ added to the module.
  std::set<Signal*> m_unitSignals;
  bool collectInterfaceObjects_(CollectType collectType);
  bool checkInterface_();
  bool collectUdpObjects_();
  void compileClockingBlock_(const FileContent* fC, NodeId id);

  CompileDesign* const m_compileDesign;
  ModuleDefinition* const m_module;
  Design* const m_design;
  SymbolTable* const m_symbols;
  ErrorContainer* const m_errors;
  CompileHelper m_helper;
  ValuedComponentI* const m_instance;
  uint32_t m_nbPorts = 0;
  bool m_hasNonNullPort = false;
  UHDM::VectorOfattribute* m_attributes = nullptr;
};

}  // namespace SURELOG

#endif /* SURELOG_COMPILEMODULE_H */
