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
 * File:   UhdmWriter.h
 * Author: alain
 *
 * Created on January 17, 2020, 9:12 PM
 */

#ifndef SURELOG_UHDMWRITER_H
#define SURELOG_UHDMWRITER_H
#pragma once

#include <Surelog/Common/Containers.h>
#include <Surelog/Common/NodeId.h>
#include <Surelog/Common/PathId.h>
#include <Surelog/Design/DesignComponent.h>
#include <Surelog/Design/ValuedComponentI.h>
#include <Surelog/DesignCompile/CompileHelper.h>
#include <Surelog/SourceCompile/VObjectTypes.h>

#include <cstdint>
#include <functional>
#include <map>
#include <set>
#include <string_view>
#include <utility>
#include <vector>

// UHDM
#include <uhdm/Serializer.h>
#include <uhdm/containers.h>
#include <uhdm/uhdm_forward_decl.h>
#include <uhdm/vpi_user.h>

#include <string>

namespace SURELOG {

class CompileDesign;
class Design;
class ExprBuilder;
class FileContent;
class ModPort;
class ModuleDefinition;
class ModuleInstance;
class Netlist;
class Signal;

class UhdmWriter final {
 public:
  using ModPortMap = std::map<ModPort*, UHDM::modport*>;
  using ComponentMap = std::map<const ValuedComponentI*, UHDM::BaseClass*>;
  using ModuleMap = std::map<std::string_view, UHDM::BaseClass*>;
  using SignalBaseClassMap = std::map<Signal*, UHDM::BaseClass*>;
  using SignalMap = std::map<std::string, Signal*, std::less<>>;
  using InstanceMap = std::map<ModuleInstance*, UHDM::BaseClass*>;
  using VpiSignalMap = std::map<std::string, UHDM::BaseClass*>;

  UhdmWriter(CompileDesign* compiler, Design* design);

  vpiHandle write(PathId uhdmFileId);

  static uint32_t getVpiDirection(VObjectType type);

  static uint32_t getVpiNetType(VObjectType type);

  static uint32_t getVpiOpType(VObjectType type);

  static uint32_t getStrengthType(VObjectType type);

  static std::string builtinGateName(VObjectType type);

 private:
  void writePorts(std::vector<Signal*>& orig_ports, UHDM::BaseClass* parent,
                  UHDM::VectorOfport* dest_ports, UHDM::VectorOfnet* dest_nets,
                  UHDM::Serializer& s, ModPortMap& modPortMap,
                  SignalBaseClassMap& signalBaseMap, SignalMap& signalMap,
                  ModuleInstance* instance = nullptr,
                  ModuleDefinition* mod = nullptr,
                  DesignComponent* typeComponent = nullptr);
  void writeNets(DesignComponent* mod, std::vector<Signal*>& orig_nets,
                 UHDM::BaseClass* parent, UHDM::VectorOfnet* dest_nets,
                 UHDM::Serializer& s, SignalBaseClassMap& signalBaseMap,
                 SignalMap& signalMap, SignalMap& portMap,
                 ModuleInstance* instance = nullptr);
  void writeDataTypes(const DesignComponent::DataTypeMap& datatypeMap,
                      UHDM::BaseClass* parent,
                      UHDM::VectorOftypespec* dest_typespecs,
                      UHDM::Serializer& s, bool setParent);
  void writeImportedSymbols(DesignComponent* mod, UHDM::Serializer& s,
                            UHDM::VectorOftypespec* typespecs);
  void writeVariables(const DesignComponent::VariableMap& orig_vars,
                      UHDM::BaseClass* parent,
                      UHDM::VectorOfvariables* dest_vars, UHDM::Serializer& s);
  void writeNetDeclAssigns(ModuleDefinition* mod,
                           const std::vector<Signal*>& orig_nets,
                           UHDM::module_inst* m, UHDM::Serializer& s,
                           SignalBaseClassMap& signalBaseMap,
                           SignalMap& portMap);
  void writeModule(ModuleDefinition* mod, UHDM::module_inst* m,
                   UHDM::Serializer& s, ModuleMap& moduleMap,
                   ModPortMap& modPortMap, ModuleInstance* instance = nullptr);
  void writeInterface(ModuleDefinition* mod, UHDM::interface_inst* m,
                      UHDM::Serializer& s, ModPortMap& modPortMap,
                      ModuleInstance* instance = nullptr);
  bool writeElabInterface(UHDM::Serializer& s, ModuleInstance* instance,
                          UHDM::interface_inst* m, ExprBuilder& exprBuilder);
  // Fire the deferred elaboration system-task diagnostics ($error/$fatal/
  // $warning/$info) stored on a module/interface DEFINITION, but only once and
  // only when the (instantiated) elaborated instance is written -- so a module
  // that is never instantiated in this configuration reports nothing.
  void fireElabSysCalls(DesignComponent* mod);
  void writeInstance(ModuleDefinition* mod, ModuleInstance* instance,
                     UHDM::any* m, CompileDesign* compileDesign,
                     ModPortMap& modPortMap, InstanceMap& instanceMap,
                     ExprBuilder& exprBuilder);
  bool writeElabModule(UHDM::Serializer& s, ModuleInstance* instance,
                       UHDM::module_inst* m, ExprBuilder& exprBuilder);
  bool writeElabProgram(UHDM::Serializer& s, ModuleInstance* instance,
                        UHDM::program* m, ModPortMap& modPortMap);
  bool writeElabGenScope(UHDM::Serializer& s, ModuleInstance* instance,
                         UHDM::gen_scope* m, ExprBuilder& exprBuilder);
  void writePackage(Package* pack, UHDM::package* p, UHDM::Serializer& s,
                    bool elaborated);

  void writeClasses(ClassNameClassDefinitionMultiMap& orig_classes,
                    UHDM::VectorOfclass_defn* dest_classes, UHDM::Serializer& s,
                    UHDM::BaseClass* parent);
  void writeClass(ClassDefinition* classDef,
                  UHDM::VectorOfclass_defn* dest_classes, UHDM::Serializer& s,
                  UHDM::BaseClass* parent);
  void writeProgram(Program* mod, UHDM::program* m, UHDM::Serializer& s,
                    ModPortMap& modPortMap, ModuleInstance* instance = nullptr);
  void writeCont_assign(Netlist* netlist, UHDM::Serializer& s,
                        DesignComponent* mod, UHDM::any* scope,
                        std::vector<UHDM::cont_assign*>* assigns);

  void lateBinding(UHDM::Serializer& s, DesignComponent* mod, UHDM::scope* m);
  UHDM::any* swapForSpecifiedVar(UHDM::Serializer& s, DesignComponent* mod,
                                 UHDM::any* tmp,
                                 UHDM::VectorOfvariables* lvariables,
                                 UHDM::variables* lvariable,
                                 std::string_view name, const UHDM::any* var,
                                 const UHDM::any* parent);
  void lateTypedefBinding(UHDM::Serializer& s, DesignComponent* mod,
                          UHDM::scope* m);
  void bindDefinitionParameters(UHDM::design* d);

  CompileDesign* const m_compileDesign;
  Design* const m_design;
  UHDM::design* m_uhdmDesign;
  ComponentMap m_componentMap;
  CompileHelper m_helper;
  std::set<DesignComponent*> m_firedElabSysCalls;
  // The initializers of the variables of the module definitions, set once
  // the instances are written: those share the definitions' continuous
  // assignments, which reference the definitions' nets.
  struct VarInit {
    ModuleDefinition* mod = nullptr;
    const FileContent* fC = nullptr;
    NodeId expr;
    UHDM::nets* dest = nullptr;
  };
  std::vector<VarInit> m_varInits;
  // The definitions' references to their parameters, and the parameters,
  // bound after the elaboration (bindDefinitionParameters).
  std::vector<std::pair<UHDM::ref_obj*, UHDM::any*>> m_paramBindings;
};

}  // namespace SURELOG

#endif /* SURELOG_UHDMWRITER_H */
