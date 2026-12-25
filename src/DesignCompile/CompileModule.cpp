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
 * File:   CompileModule.cpp
 * Author: alain
 *
 * Created on March 22, 2018, 9:43 PM
 */

#include "Surelog/DesignCompile/CompileModule.h"

#include "Surelog/CommandLine/CommandLineParser.h"
#include "Surelog/Common/FileSystem.h"
#include "Surelog/Common/NodeId.h"
#include "Surelog/Common/SymbolId.h"
#include "Surelog/Design/ClockingBlock.h"
#include "Surelog/Design/Design.h"
#include "Surelog/Design/FileCNodeId.h"
#include "Surelog/Design/FileContent.h"
#include "Surelog/Design/ModuleDefinition.h"
#include "Surelog/Design/ModuleInstance.h"
#include "Surelog/Design/Signal.h"
#include "Surelog/Design/VObject.h"
#include "Surelog/Design/ValuedComponentI.h"
#include "Surelog/DesignCompile/CompileDesign.h"
#include "Surelog/DesignCompile/CompileHelper.h"
#include "Surelog/ErrorReporting/Error.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/ErrorReporting/Location.h"
#include "Surelog/Expression/ExprBuilder.h"
#include "Surelog/Expression/Value.h"
#include "Surelog/Library/Library.h"
#include "Surelog/SourceCompile/Compiler.h"
#include "Surelog/SourceCompile/SymbolTable.h"
#include "Surelog/SourceCompile/VObjectTypes.h"
#include "Surelog/Utils/StringUtils.h"

// UHDM
#include <uhdm/ExprEval.h>
#include <uhdm/Serializer.h>
#include <uhdm/always.h>
#include <uhdm/assignment.h>
#include <uhdm/clocking_block.h>
#include <uhdm/constant.h>
#include <uhdm/cont_assign.h>
#include <uhdm/containers.h>
#include <uhdm/final_stmt.h>
#include <uhdm/initial.h>
#include <uhdm/io_decl.h>
#include <uhdm/logic_net.h>
#include <uhdm/module_array.h>
#include <uhdm/property_decl.h>
#include <uhdm/ref_module.h>
#include <uhdm/ref_obj.h>
#include <uhdm/sequence_decl.h>
#include <uhdm/table_entry.h>
#include <uhdm/udp_defn.h>
#include <uhdm/vpi_user.h>

#include <cstdint>
#include <map>
#include <set>
#include <stack>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace SURELOG {

int32_t FunctorCompileModule::operator()() const {
  CompileModule* instance = new CompileModule(
      m_compileDesign, m_module, m_design, m_symbols, m_errors, m_instance);
  instance->compile();
  delete instance;
  return 0;
}

bool CompileModule::compile() {
  const FileContent* const fC = m_module->m_fileContents[0];
  NodeId nodeId = m_module->m_nodeIds[0];
  Location loc(fC->getFileId(nodeId), fC->Line(nodeId), fC->Column(nodeId),
               m_symbols->registerSymbol(m_module->getName()));
  VObjectType moduleType = fC->Type(nodeId);
  ErrorDefinition::ErrorType errType = ErrorDefinition::COMP_COMPILE_MODULE;
  switch (moduleType) {
    case VObjectType::paLoop_generate_construct:
    case VObjectType::paConditional_generate_construct:
    case VObjectType::paGenerate_begin_end_block:
    case VObjectType::paGenerate_item:
    case VObjectType::paGenerate_module_conditional_statement:
    case VObjectType::paGenerate_module_loop_statement:
    case VObjectType::paGenerate_module_block:
    case VObjectType::paGenerate_module_item:
    case VObjectType::paGenerate_module_named_block:
    case VObjectType::paGenerate_interface_conditional_statement:
    case VObjectType::paGenerate_interface_loop_statement:
    case VObjectType::paGenerate_interface_block:
    case VObjectType::paGenerate_interface_item:
    case VObjectType::paGenerate_interface_named_block:
    case VObjectType::paGenerate_region:
      errType = ErrorDefinition::COMP_COMPILE_GENERATE_BLOCK;
      break;
    case VObjectType::paInterface_declaration:
      errType = ErrorDefinition::COMP_COMPILE_INTERFACE;
      break;
    case VObjectType::paUdp_declaration:
      errType = ErrorDefinition::COMP_COMPILE_UDP;
      break;
    case VObjectType::paChecker_declaration:
      errType = ErrorDefinition::COMP_COMPILE_CHECKER;
      break;
    default:
      break;
  }

  m_module->setDesignElement(fC->getDesignElement(m_module->getName()));

  // LRM 27.3: generate regions cannot nest (ivtest br_gh1117).
  if (moduleType == VObjectType::paModule_declaration ||
      moduleType == VObjectType::paInterface_declaration ||
      moduleType == VObjectType::paProgram_declaration) {
    for (NodeId region :
         fC->sl_collect_all(nodeId, VObjectType::paGenerate_region)) {
      for (NodeId p = fC->Parent(region); p && p != nodeId; p = fC->Parent(p)) {
        if (fC->Type(p) != VObjectType::paGenerate_region) continue;
        Location rloc(fC->getFileId(region), fC->Line(region),
                      fC->Column(region), m_symbols->registerSymbol(""));
        Error err(ErrorDefinition::COMP_NESTED_GENERATE_REGION, rloc);
        m_errors->addError(err);
        break;
      }
    }
  }

  CommandLineParser* clp =
      m_compileDesign->getCompiler()->getCommandLineParser();
  auto& blackboxModules = clp->getBlackBoxModules();
  bool skipModule = false;
  std::string libName;
  if (!m_module->getFileContents().empty())
    libName = m_module->getFileContents()[0]->getLibrary()->getName();
  const std::string_view modName = m_module->getName();
  if (blackboxModules.find(modName) != blackboxModules.end()) {
    errType = ErrorDefinition::COMP_SKIPPING_BLACKBOX_MODULE;
    skipModule = true;
  }
  auto& blackboxInstances = clp->getBlackBoxInstances();
  std::string instanceName;
  if (m_instance) {
    if (ModuleInstance* inst =
            valuedcomponenti_cast<ModuleInstance*>(m_instance)) {
      instanceName = inst->getFullPathName();
    }
  }
  if (blackboxInstances.find(instanceName) != blackboxInstances.end()) {
    errType = ErrorDefinition::COMP_SKIPPING_BLACKBOX_INSTANCE;
    skipModule = true;
  }
  if (blackboxInstances.find(modName) != blackboxInstances.end()) {
    errType = ErrorDefinition::COMP_SKIPPING_BLACKBOX_INSTANCE;
    skipModule = true;
  }

  Error err(errType, loc);
  ErrorContainer* errors =
      new ErrorContainer(m_symbols, m_errors->getLogListener());
  errors->registerCmdLine(clp);
  errors->addError(err);
  errors->printMessage(err, clp->muteStdout());
  delete errors;

  if (skipModule) {
    return true;
  }

  switch (moduleType) {
    case VObjectType::paModule_declaration:
      if (!collectModuleObjects_(CollectType::FUNCTION)) return false;
      if (!collectModuleObjects_(CollectType::DEFINITION)) return false;
      if (!collectModuleObjects_(CollectType::GENERATE_REGIONS)) return false;
      if (!collectModuleObjects_(CollectType::OTHER)) return false;
      importUnitScopeSignals_();
      checkDuplicateSignals_();
      checkPortNetConsistency_();
      checkNonAnsiPortRedeclaration_();
      checkGenvarLoops_();
      if (!checkModule_()) return false;
      break;
    case VObjectType::paLoop_generate_construct:
    case VObjectType::paConditional_generate_construct:
    case VObjectType::paGenerate_item:
    case VObjectType::paGenerate_begin_end_block:
    case VObjectType::paGenerate_module_conditional_statement:
    case VObjectType::paGenerate_module_loop_statement:
    case VObjectType::paGenerate_module_block:
    case VObjectType::paGenerate_module_item:
    case VObjectType::paGenerate_module_named_block:
    case VObjectType::paGenerate_region:
      if (!collectModuleObjects_(CollectType::FUNCTION)) return false;
      if (!collectModuleObjects_(CollectType::DEFINITION)) return false;
      if (!collectModuleObjects_(CollectType::OTHER)) return false;
      if (!checkModule_()) return false;
      break;
    case VObjectType::paInterface_declaration:
      if (!collectInterfaceObjects_(CollectType::FUNCTION)) return false;
      if (!collectInterfaceObjects_(CollectType::DEFINITION)) return false;
      if (!collectModuleObjects_(CollectType::GENERATE_REGIONS)) return false;
      if (!collectInterfaceObjects_(CollectType::OTHER)) return false;
      importUnitScopeSignals_();
      checkDuplicateSignals_();
      checkGenvarLoops_();
      if (!checkInterface_()) return false;
      break;
    case VObjectType::paGenerate_interface_conditional_statement:
    case VObjectType::paGenerate_interface_loop_statement:
    case VObjectType::paGenerate_interface_block:
    case VObjectType::paGenerate_interface_item:
    case VObjectType::paGenerate_interface_named_block:
      if (!collectInterfaceObjects_(CollectType::FUNCTION)) return false;
      if (!collectInterfaceObjects_(CollectType::DEFINITION)) return false;
      if (!collectInterfaceObjects_(CollectType::OTHER)) return false;
      if (!checkInterface_()) return false;
      break;
    case VObjectType::paUdp_declaration:
      if (!collectUdpObjects_()) return false;
      break;
    case VObjectType::paChecker_declaration:
      break;
    default:
      break;
  }

  switch (moduleType) {
    case VObjectType::paModule_declaration:
    case VObjectType::paInterface_declaration:
    case VObjectType::paUdp_declaration:
      do {
        VObject current = fC->Object(nodeId);
        nodeId = current.m_child;
      } while (nodeId &&
               (fC->Type(nodeId) != VObjectType::paAttribute_instance));
      if (nodeId) {
        if (UHDM::VectorOfattribute* attributes = m_helper.compileAttributes(
                m_module, fC, nodeId, m_compileDesign, nullptr)) {
          m_module->Attributes(attributes);
        }
      }

      break;
    default:
      break;
  }

  return true;
}

// A variable declared at file scope belongs to the compilation-unit scope
// ($unit, LRM 3.12.1) and is visible to every module of the unit.  Surelog
// compiles such declarations onto the FileContent but never elaborates them,
// so a reference from a module body used to bind to a fabricated implicit net
// (and a procedural write to it raised UH0718).  Give every module that
// references one -- and does not declare the name itself -- the $unit
// signal as one of its own, so it is elaborated like a module variable.
void CompileModule::importUnitScopeSignals_() {
  const FileContent* const fC = m_module->m_fileContents[0];
  const NodeId modId = m_module->m_nodeIds[0];

  // Candidate $unit signals: the module's own file first, then any other
  // file of the design (by default every file belongs to one unit).
  std::map<std::string_view, Signal*> unitSigs;
  std::set<std::string_view> ambiguous;
  auto collect = [&](const FileContent* file, bool own) {
    for (Signal* sig : const_cast<FileContent*>(file)->getSignals()) {
      const std::string_view name = sig->getName();
      auto [itr, inserted] = unitSigs.emplace(name, sig);
      if (!inserted && !own && itr->second != sig &&
          itr->second->getFileContent() != fC) {
        ambiguous.insert(name);
      }
    }
  };
  collect(fC, true);
  for (const auto& p :
       m_compileDesign->getCompiler()->getDesign()->getAllFileContents()) {
    if (p.second != fC) collect(p.second, false);
  }
  for (std::string_view name : ambiguous) unitSigs.erase(name);
  if (unitSigs.empty()) return;

  // Names the module declares itself shadow the $unit ones.
  for (Signal* sig : m_module->getPorts()) unitSigs.erase(sig->getName());
  for (Signal* sig : m_module->getSignals()) unitSigs.erase(sig->getName());
  if (unitSigs.empty()) return;

  // Keep only the names the module body actually references.
  std::set<std::string_view> referenced;
  std::stack<NodeId> stack;
  if (NodeId child = fC->Child(modId)) stack.push(child);
  while (!stack.empty()) {
    NodeId id = stack.top();
    stack.pop();
    if (fC->Type(id) == VObjectType::slStringConst) {
      const std::string_view name = fC->SymName(id);
      if (unitSigs.find(name) != unitSigs.end()) referenced.insert(name);
    }
    if (NodeId sibling = fC->Sibling(id)) stack.push(sibling);
    if (NodeId child = fC->Child(id)) stack.push(child);
  }
  for (std::string_view name : referenced) {
    m_module->getSignals().push_back(unitSigs[name]);
    m_unitSignals.insert(unitSigs[name]);
  }
}

// Two declarations of one name in the same module scope are illegal
// (LRM 3.13): `reg [7:0] value, value;`, `wire w; logic w;`.  They were
// accepted silently and the second one shadowed the first.  A port and the
// ONE net/variable declaration that completes it (`output q; reg q;`) are
// separate lists (m_ports / getSignals) and are not compared here.  A PORT
// redeclared in the body (an ANSI `output [3:0] foo` followed by `reg [3:0]
// foo;`) is illegal as well but common in older RTL and accepted by other
// tools, so port names are left alone.
void CompileModule::checkSpecparamUse_(const FileContent* fC, NodeId expr) {
  if (m_specparams.empty() || !expr) return;
  for (NodeId n : fC->sl_collect_all(expr, VObjectType::slStringConst)) {
    const std::string_view nm = fC->SymName(n);
    if (m_specparams.find(nm) == m_specparams.end()) continue;
    Location loc(fC->getFileId(n), fC->Line(n), fC->Column(n),
                 m_symbols->registerSymbol(nm));
    Error err(ErrorDefinition::COMP_SPECPARAM_IN_CONSTANT_EXPR, loc);
    m_errors->addError(err);
  }
}

// LRM 27.4: a genvar cannot be the index of two nested loop generate
// constructs -- an inner `for (i = ...)` inside an outer loop over `i` used
// to elaborate silently, the inner loop rewriting the outer one's index.  An
// inner loop that declares its own genvar (inline, or `genvar i;` in the
// outer loop's scope) is legal.  The parse tree keeps no node for the inline
// `genvar` keyword, but Genvar_initialization then starts before its
// identifier.  (A non-genvar index -- `integer i; for (i = 0; ...)` -- is
// illegal too but common in real RTL and accepted by other tools, so it is
// not reported.)
void CompileModule::checkGenvarLoops_() {
  if (m_module->m_fileContents.empty()) return;
  const FileContent* fC = m_module->m_fileContents[0];
  NodeId modId = m_module->m_nodeIds[0];
  std::vector<NodeId> loops =
      fC->sl_collect_all(modId, VObjectType::paLoop_generate_construct);
  if (loops.empty()) return;
  // Genvar declarations of `name` in the subtree `root`.
  auto declaresGenvar = [fC](NodeId root, std::string_view name) {
    for (NodeId d : fC->sl_collect_all(root, VObjectType::paGenvar_declaration))
      for (NodeId id : fC->sl_collect_all(d, VObjectType::slStringConst))
        if (fC->SymName(id) == name) return true;
    return false;
  };
  // The index of a loop, and whether the loop declares it inline.
  auto loopIndex = [fC](NodeId loop, NodeId& id, bool& inlineDecl) {
    NodeId init = fC->Child(loop);
    if (fC->Type(init) != VObjectType::paGenvar_initialization &&
        fC->Type(init) != VObjectType::paGenvar_decl_assignment)
      return false;
    id = fC->Child(init);
    if (fC->Type(id) != VObjectType::slStringConst) return false;
    inlineDecl =
        fC->Line(init) != fC->Line(id) || fC->Column(init) != fC->Column(id);
    return true;
  };
  for (NodeId loop : loops) {
    NodeId id;
    bool inlineDecl = false;
    if (!loopIndex(loop, id, inlineDecl) || inlineDecl) continue;
    const std::string_view name = fC->SymName(id);
    ErrorDefinition::ErrorType errType = ErrorDefinition::NO_ERROR_MESSAGE;
    for (NodeId p = fC->Parent(loop); p && p != modId; p = fC->Parent(p)) {
      if (fC->Type(p) != VObjectType::paLoop_generate_construct) continue;
      NodeId pid;
      bool pinline = false;
      if (loopIndex(p, pid, pinline) && fC->SymName(pid) == name &&
          !declaresGenvar(p, name)) {
        errType = ErrorDefinition::COMP_GENVAR_NESTED_REUSE;
        break;
      }
    }
    if (errType == ErrorDefinition::NO_ERROR_MESSAGE) continue;
    Location loc(fC->getFileId(id), fC->Line(id), fC->Column(id),
                 m_symbols->registerSymbol(name));
    Error err(errType, loc);
    m_errors->addError(err);
  }
}

void CompileModule::checkDuplicateSignals_() {
  // An escaped identifier is spelled with or without its `\` and trailing
  // blank depending on where it was recorded (`input \ip[9] ; wire \ip[9] ;`
  // in a Vivado netlist).
  auto norm = [](std::string_view n) {
    if (!n.empty() && n.front() == '\\') n.remove_prefix(1);
    while (!n.empty() && n.back() == ' ') n.remove_suffix(1);
    return n;
  };
  std::set<std::string_view> portNames;
  for (Signal* port : m_module->getPorts())
    portNames.insert(norm(port->getName()));
  // Only declarations written in THIS module's body: a wildcard-imported
  // package variable shadowed by a local one (`import p::*; string m;`) is
  // legal, and lands in the same list.
  const FileContent* modFC = m_module->m_fileContents[0];
  const NodeId modId = m_module->m_nodeIds[0];
  auto inModule = [&](Signal* sig) {
    const FileContent* f = sig->getFileContent();
    if (f != modFC) return false;
    uint32_t l = f->Line(sig->getNodeId());
    return l >= modFC->Line(modId) && l <= modFC->EndLine(modId);
  };
  std::map<std::string_view, Signal*> seen;
  for (Signal* sig : m_module->getSignals()) {
    if (m_unitSignals.count(sig)) continue;
    if (!inModule(sig)) continue;
    if (portNames.count(norm(sig->getName()))) continue;
    const FileContent* fC = sig->getFileContent();
    if (fC->Type(sig->getNodeId()) != VObjectType::slStringConst) continue;
    auto [itr, inserted] = seen.emplace(norm(sig->getName()), sig);
    if (inserted) continue;
    Signal* prev = itr->second;
    const FileContent* pfC = prev->getFileContent();
    // One declaration registered twice (UVM's package globals reach a
    // module's list once per compile pass) is not a redefinition.
    if (pfC == fC && prev->getNodeId() == sig->getNodeId()) continue;
    // A direction declaration and the net/variable declaration completing
    // it (`input \ip[0] ; wire \ip[0] ;` behind an explicit port expression
    // `.ip({\ip[1] , \ip[0] })`, where `\ip[0]` is not a port name).
    if (prev->getDirection() != VObjectType::slNoType ||
        sig->getDirection() != VObjectType::slNoType)
      continue;
    Location loc1(fC->getFileId(sig->getNodeId()), fC->Line(sig->getNodeId()),
                  fC->Column(sig->getNodeId()),
                  m_symbols->registerSymbol(sig->getName()));
    Location loc2(pfC->getFileId(prev->getNodeId()),
                  pfC->Line(prev->getNodeId()), pfC->Column(prev->getNodeId()),
                  m_symbols->registerSymbol(prev->getName()));
    Error err(ErrorDefinition::COMP_MULTIPLY_DEFINED_SIGNAL, loc1, loc2);
    m_errors->addError(err);
  }
}

// A non-ANSI port is declared by at most one direction declaration and at
// most one net or variable declaration, and a direction declaration that
// carries a net type or a data type declares it completely (LRM 23.2.2.1):
//   input x;  input x;              // two direction declarations
//   input x;  wire x;  reg x;       // two net / variable declarations
//   input integer x;  wire x;       // already completely declared
//   real x;  output integer x;      // (in either order)
// Only the module's own top-level items are looked at: a generate block or
// a task declares a NEW `x` in its own scope.
void CompileModule::checkNonAnsiPortRedeclaration_() {
  if (m_module->m_fileContents.empty()) return;
  const FileContent* fC = m_module->m_fileContents[0];
  const NodeId modId = m_module->m_nodeIds[0];
  struct Decls {
    std::vector<NodeId> dirs;    // direction declarations
    std::vector<NodeId> bodies;  // net / variable declarations
    NodeId complete;             // a direction declaration with a type
  };
  std::map<std::string_view, Decls> decls;
  std::vector<std::string_view> order;
  auto entry = [&](std::string_view name) -> Decls& {
    auto [it, inserted] = decls.try_emplace(name);
    if (inserted) order.push_back(name);
    return it->second;
  };
  // Names listed by a List_of_*_identifiers / List_of_*_assignments node.
  auto names = [fC](NodeId list, std::vector<NodeId>& out) {
    for (NodeId c = fC->Child(list); c; c = fC->Sibling(c)) {
      if (fC->Type(c) == VObjectType::slStringConst) {
        out.push_back(c);
      } else if (NodeId n = fC->Child(c);
                 n && fC->Type(n) == VObjectType::slStringConst) {
        out.push_back(n);  // Net_decl_assignment / Variable_decl_assignment
      }
    }
  };
  for (NodeId item = fC->Child(modId); item; item = fC->Sibling(item)) {
    if (fC->Type(item) != VObjectType::paModule_item) continue;
    NodeId n = fC->Child(item);
    if (fC->Type(n) == VObjectType::paPort_declaration) {
      NodeId dir = fC->Child(n);
      while (dir && fC->Type(dir) == VObjectType::paAttribute_instance)
        dir = fC->Sibling(dir);
      const VObjectType dt = fC->Type(dir);
      if (dt != VObjectType::paInput_declaration &&
          dt != VObjectType::paOutput_declaration &&
          dt != VObjectType::paInout_declaration)
        continue;
      bool typed = false;
      NodeId list;
      for (NodeId c = fC->Child(dir); c; c = fC->Sibling(c)) {
        const VObjectType ct = fC->Type(c);
        if (ct == VObjectType::paNet_port_type ||
            ct == VObjectType::paVariable_port_type) {
          for (NodeId t = fC->Child(c); t; t = fC->Sibling(t)) {
            const VObjectType tt = fC->Type(t);
            if (tt == VObjectType::paData_type_or_implicit) {
              NodeId d = fC->Child(t);
              if (d && fC->Type(d) == VObjectType::paData_type) typed = true;
            } else if (tt != VObjectType::paPacked_dimension &&
                       tt != VObjectType::paSigning_Signed &&
                       tt != VObjectType::paSigning_Unsigned) {
              typed = true;  // a net type keyword or a data type
            }
          }
        } else if (ct == VObjectType::paList_of_port_identifiers ||
                   ct == VObjectType::paList_of_variable_identifiers ||
                   ct == VObjectType::paList_of_variable_port_identifiers) {
          list = c;
        }
      }
      if (!list) continue;
      std::vector<NodeId> ids;
      names(list, ids);
      for (NodeId id : ids) {
        Decls& d = entry(fC->SymName(id));
        d.dirs.push_back(id);
        if (typed && !d.complete) d.complete = id;
      }
      continue;
    }
    // Module_item > Non_port_module_item > Module_or_generate_item >
    // Module_common_item > Module_or_generate_item_declaration >
    // Package_or_generate_item_declaration > Net/Data_declaration
    while (n) {
      const VObjectType t = fC->Type(n);
      if (t != VObjectType::paNon_port_module_item &&
          t != VObjectType::paModule_or_generate_item &&
          t != VObjectType::paModule_common_item &&
          t != VObjectType::paModule_or_generate_item_declaration &&
          t != VObjectType::paPackage_or_generate_item_declaration)
        break;
      n = fC->Child(n);
    }
    if (!n) continue;
    NodeId list;
    if (fC->Type(n) == VObjectType::paNet_declaration) {
      for (NodeId c = fC->Child(n); c; c = fC->Sibling(c))
        if (fC->Type(c) == VObjectType::paList_of_net_decl_assignments)
          list = c;
    } else if (fC->Type(n) == VObjectType::paData_declaration) {
      NodeId v = fC->Child(n);
      while (v && (fC->Type(v) == VObjectType::paConst_type ||
                   fC->Type(v) == VObjectType::paVar_type ||
                   fC->Type(v) == VObjectType::paLifetime_Static ||
                   fC->Type(v) == VObjectType::paLifetime_Automatic))
        v = fC->Sibling(v);
      if (!v || fC->Type(v) != VObjectType::paVariable_declaration) continue;
      for (NodeId c = fC->Child(v); c; c = fC->Sibling(c))
        if (fC->Type(c) == VObjectType::paList_of_variable_decl_assignments)
          list = c;
    }
    if (!list) continue;
    std::vector<NodeId> ids;
    names(list, ids);
    for (NodeId id : ids) {
      entry(fC->SymName(id)).bodies.push_back(id);
    }
  }
  auto report = [&](NodeId id, NodeId prev) {
    Location loc1(fC->getFileId(id), fC->Line(id), fC->Column(id),
                  m_symbols->registerSymbol(fC->SymName(id)));
    Location loc2(fC->getFileId(prev), fC->Line(prev), fC->Column(prev),
                  m_symbols->registerSymbol(fC->SymName(prev)));
    Error err(ErrorDefinition::COMP_MULTIPLY_DEFINED_SIGNAL, loc1, loc2);
    m_errors->addError(err);
  };
  auto before = [fC](NodeId a, NodeId b) {
    return fC->Line(a) < fC->Line(b) ||
           (fC->Line(a) == fC->Line(b) && fC->Column(a) < fC->Column(b));
  };
  for (std::string_view name : order) {
    const Decls& d = decls[name];
    if (d.dirs.empty()) continue;  // not a port: checkDuplicateSignals_
    if (d.dirs.size() > 1) {
      report(d.dirs[1], d.dirs[0]);
    } else if (d.bodies.size() > 1) {
      report(d.bodies[1], d.bodies[0]);
    } else if (d.complete && !d.bodies.empty()) {
      NodeId b = d.bodies[0];
      if (before(b, d.complete))
        report(d.complete, b);
      else
        report(b, d.complete);
    }
  }
}

// A non-ANSI port declared with a range or a type, and declared again as a
// net or variable, must be declared consistently (LRM 23.2.2.1):
//   output [15:0] x;  shortint x;    // a range with an atom type
//   output [3:0]  x;  real x;        // a range with a non-integral type
//   output [7:0]  x;  reg [3:0] x;   // two different ranges
// Ranges are compared by VALUE (`[W-1:0]` and `[7:0]` agree when W is 8),
// and only when both fold to constants.
void CompileModule::checkPortNetConsistency_() {
  const FileContent* modFC = m_module->m_fileContents[0];
  std::map<std::string_view, Signal*> body;
  for (Signal* s : m_module->getSignals()) {
    if (m_unitSignals.count(s)) continue;
    if (s->getDirection() != VObjectType::slNoType) continue;
    if (s->getFileContent() != modFC) continue;
    body.emplace(s->getName(), s);
  }
  // [msb, lsb] of a Packed_dimension `[a:b]`, when both fold.
  auto bounds = [&](const FileContent* fC, NodeId pd, int64_t& msb,
                    int64_t& lsb) -> bool {
    NodeId range = fC->Child(pd);
    if (!range || fC->Type(range) != VObjectType::paConstant_range)
      return false;
    NodeId l = fC->Child(range);
    NodeId r = l ? fC->Sibling(l) : InvalidNodeId;
    if (!l || !r || fC->Sibling(pd)) return false;  // one dimension only
    // The legacy Value engine: unlike compileExpression it creates no UHDM
    // object, so the check leaves the design's object statistics alone.
    auto fold = [&](NodeId n, int64_t& v) {
      ExprBuilder eb;
      eb.seterrorReporting(m_errors, m_symbols);
      eb.setDesign(m_compileDesign->getCompiler()->getDesign());
      Value* val = eb.evalExpr(fC, n, m_module, true);
      bool ok = val && val->isValid();
      if (ok) v = val->getValueL();
      if (val) eb.deleteValue(val);
      return ok;
    };
    return fold(l, msb) && fold(r, lsb);
  };
  for (Signal* port : m_module->getPorts()) {
    NodeId pd = port->getPackedDimension();
    if (!pd) continue;
    auto itr = body.find(port->getName());
    if (itr == body.end() || itr->second == port) continue;
    Signal* sig = itr->second;
    const FileContent* pfC = port->getFileContent();
    const FileContent* fC = sig->getFileContent();
    bool bad = false;
    if (NodeId sd = sig->getPackedDimension()) {
      // Identical source text agrees without folding anything: folding
      // allocates UHDM objects, which would show in every design's object
      // statistics for the common `output [7:0] q; reg [7:0] q;`.
      auto text = [](const FileContent* f, NodeId n) {
        std::string t;
        std::stack<NodeId> st;
        st.push(n);
        while (!st.empty()) {
          NodeId c = st.top();
          st.pop();
          const std::string_view sym = f->SymName(c);
          t.append(sym).append("|").append(std::to_string((int)f->Type(c)));
          if (NodeId sib = f->Sibling(c); sib && c != n) st.push(sib);
          if (NodeId ch = f->Child(c)) st.push(ch);
        }
        return t;
      };
      int64_t pm = 0, pl = 0, sm = 0, sl = 0;
      if (text(pfC, pd) != text(fC, sd) && bounds(pfC, pd, pm, pl) &&
          bounds(fC, sd, sm, sl))
        bad = (pm != sm) || (pl != sl);
    } else {
      // Without a range of its own, only a declaration that takes the
      // port's range may complete it: an implicit / net-type / reg / logic /
      // bit declaration.  An atom (`shortint`), `real`, `string` or user
      // type (typedef, enum, struct) brings its own shape.
      switch (sig->getType()) {
        case VObjectType::paIntVec_TypeReg:
        case VObjectType::paIntVec_TypeLogic:
        case VObjectType::paIntVec_TypeBit:
          // A VARIABLE without a range is 1 bit wide, not the port's range:
          // `output [7:0] x; reg x;`.
          bad = true;
          break;
        case VObjectType::slNoType:
        case VObjectType::paData_type_or_implicit:
        case VObjectType::paImplicit_data_type:
        case VObjectType::paNetType_Wire:
        case VObjectType::paNetType_Tri:
        case VObjectType::paNetType_Tri0:
        case VObjectType::paNetType_Tri1:
        case VObjectType::paNetType_TriAnd:
        case VObjectType::paNetType_TriOr:
        case VObjectType::paNetType_TriReg:
        case VObjectType::paNetType_Wand:
        case VObjectType::paNetType_Wor:
        case VObjectType::paNetType_Uwire:
        case VObjectType::paNetType_Supply0:
        case VObjectType::paNetType_Supply1:
          break;
        default:
          bad = true;
          break;
      }
      // A user type (`T x;` with T a typedef, enum or struct) is not
      // recorded on the Signal at all: read it off the declaration.
      if (!bad) {
        NodeId n = sig->getNodeId();
        while (n && fC->Type(n) != VObjectType::paVariable_declaration &&
               fC->Type(n) != VObjectType::paData_declaration &&
               fC->Type(n) != VObjectType::paInterface_port_declaration &&
               fC->Type(n) != VObjectType::paModule_item)
          n = fC->Parent(n);
        // `T x;` with T a type parses as an interface port declaration
        // (T could name an interface); with a direction and a range already
        // declared for x it is inconsistent whichever T is.
        if (n && fC->Type(n) == VObjectType::paInterface_port_declaration)
          bad = true;
        if (n && fC->Type(n) == VObjectType::paData_declaration)
          n = fC->Child(n);
        if (n && fC->Type(n) == VObjectType::paVariable_declaration) {
          NodeId dt = fC->Child(n);
          if (dt && fC->Type(dt) == VObjectType::paData_type) {
            NodeId t = fC->Child(dt);
            VObjectType tt = t ? fC->Type(t) : VObjectType::slNoType;
            if (tt == VObjectType::slStringConst ||
                tt == VObjectType::paStruct_union ||
                tt == VObjectType::paClass_scope ||
                tt == VObjectType::paPs_or_hierarchical_identifier)
              bad = true;
          }
        }
      }
    }
    if (!bad) continue;
    Location loc1(fC->getFileId(sig->getNodeId()), fC->Line(sig->getNodeId()),
                  fC->Column(sig->getNodeId()),
                  m_symbols->registerSymbol(sig->getName()));
    Location loc2(pfC->getFileId(port->getNodeId()),
                  pfC->Line(port->getNodeId()), pfC->Column(port->getNodeId()),
                  m_symbols->registerSymbol(port->getName()));
    Error err(ErrorDefinition::COMP_INCONSISTENT_PORT_DECLARATION, loc1, loc2);
    m_errors->addError(err);
  }
}

// LRM 29.3.6: every UDP table entry gives one symbol per input, and the
// output (combinational) or current / next state (sequential) is ONE
// symbol.  `0 1 : 0` for a one-input UDP and `0 : 0 0` were accepted
// (ivtest br_gh1175a..e).  A UDP has exactly one output, its first port.
static void reportUdpEntry(CompileDesign* compileDesign, const FileContent* fC,
                           NodeId where, const std::string& what) {
  ErrorContainer* errors = compileDesign->getCompiler()->getErrorContainer();
  SymbolTable* symbols = compileDesign->getCompiler()->getSymbolTable();
  Location loc(fC->getFileId(where), fC->Line(where), fC->Column(where),
               symbols->registerSymbol(what));
  Error err(ErrorDefinition::COMP_UDP_INVALID_TABLE_ENTRY, loc);
  errors->addError(err);
}

bool CompileModule::collectUdpObjects_() {
  uint32_t udpInputs = 0;
  auto checkUdpEntryInputs = [this, &udpInputs](UHDM::udp_defn* defn,
                                                const FileContent* fC,
                                                NodeId list, uint32_t nb) {
    (void)defn;
    // Counted from the input declarations: an ANSI header
    // (`primitive p(output o, input a)`) creates no io_decl to count.
    if (udpInputs == 0) return;
    const uint32_t inputs = udpInputs;
    if (nb != inputs)
      reportUdpEntry(m_compileDesign, fC, list,
                     std::to_string(nb) + " input symbols for " +
                         std::to_string(inputs) +
                         (inputs == 1 ? " input" : " inputs"));
  };
  auto checkUdpEntrySymbol = [this](UHDM::udp_defn* defn, const FileContent* fC,
                                    NodeId field, const char* what) {
    NodeId sym = fC->Child(field);
    // next_state ::= output_symbol | `-`
    if (sym && fC->Type(sym) == VObjectType::paOutput_symbol)
      sym = fC->Child(sym);
    if (!sym) return;
    const VObjectType t = fC->Type(sym);
    if (t != VObjectType::slIntConst && t != VObjectType::slStringConst &&
        t != VObjectType::paIntegral_number &&
        t != VObjectType::paSimple_identifier)
      return;  // `?`, `-`, `*`: one symbol
    if (fC->SymName(sym).size() != 1)
      reportUdpEntry(m_compileDesign, fC, field,
                     std::string(what) + " must be one symbol, got \"" +
                         std::string(fC->SymName(sym)) + "\"");
  };
  UHDM::Serializer& s = m_compileDesign->getSerializer();
  const FileContent* const fC = m_module->m_fileContents[0];
  NodeId id = m_module->m_nodeIds[0];
  VObject current = fC->Object(id);
  std::stack<NodeId> stack;
  stack.push(id);
  m_module->m_udpDefn = s.MakeUdp_defn();
  UHDM::udp_defn* defn = m_module->m_udpDefn;
  while (!stack.empty()) {
    id = stack.top();
    stack.pop();
    current = fC->Object(id);
    VObjectType type = fC->Type(id);
    switch (type) {
      case VObjectType::paUdp_declaration:
      case VObjectType::paUdp_nonansi_declaration:
      case VObjectType::paUdp_ansi_declaration: {
        NodeId Attributes = fC->Child(id);
        if (fC->Type(Attributes) == VObjectType::paAttribute_instance) {
          if (UHDM::VectorOfattribute* attributes = m_helper.compileAttributes(
                  m_module, fC, Attributes, m_compileDesign, defn)) {
            defn->Attributes(attributes);
          }
        }
        break;
      }
      case VObjectType::paUdp_port_list: {
        std::vector<UHDM::io_decl*>* ios = defn->Io_decls();
        if (ios == nullptr) {
          defn->Io_decls(s.MakeIo_declVec());
          ios = defn->Io_decls();
        }
        NodeId port = fC->Child(id);
        while (port) {
          UHDM::io_decl* io = s.MakeIo_decl();
          const std::string_view name = fC->SymName(port);
          fC->populateCoreMembers(port, port, io);
          io->VpiName(name);
          io->VpiParent(defn);
          ios->push_back(io);
          port = fC->Sibling(port);
        }
        break;
      }
      case VObjectType::paUdp_output_declaration:
      case VObjectType::paUdp_reg_declaration: {
        NodeId Output = fC->Child(id);
        UHDM::logic_net* net = s.MakeLogic_net();
        if (fC->Type(Output) == VObjectType::paAttribute_instance) {
          if (UHDM::VectorOfattribute* attributes = m_helper.compileAttributes(
                  m_module, fC, Output, m_compileDesign, net)) {
            net->Attributes(attributes);
          }
          while (fC->Type(Output) == VObjectType::paAttribute_instance)
            Output = fC->Sibling(Output);
        }

        const std::string_view outputname = fC->SymName(Output);
        fC->populateCoreMembers(id, id, net);
        net->VpiParent(defn);
        if (std::vector<UHDM::io_decl*>* ios = defn->Io_decls()) {
          for (auto io : *ios) {
            if (io->VpiName() == outputname) {
              if (io->Expr() == nullptr)
                io->Expr(net);  // reg def do not override output def
              net->VpiName(io->VpiName());
              io->VpiDirection(vpiOutput);
              break;
            }
          }
        }
        break;
      }
      case VObjectType::paUdp_input_declaration: {
        NodeId Indentifier_list = fC->Child(id);
        UHDM::VectorOfattribute* attributes = nullptr;
        if (fC->Type(Indentifier_list) == VObjectType::paAttribute_instance) {
          attributes = m_helper.compileAttributes(
              m_module, fC, Indentifier_list, m_compileDesign, nullptr);
          while (fC->Type(Indentifier_list) ==
                 VObjectType::paAttribute_instance)
            Indentifier_list = fC->Sibling(Indentifier_list);
        }
        NodeId Identifier = fC->Child(Indentifier_list);
        while (Identifier) {
          udpInputs++;
          const std::string_view inputname = fC->SymName(Identifier);
          if (std::vector<UHDM::io_decl*>* ios = defn->Io_decls()) {
            UHDM::logic_net* net = s.MakeLogic_net();
            fC->populateCoreMembers(id, id, net);
            if (attributes != nullptr) {
              net->Attributes(attributes);
              for (auto a : *attributes) a->VpiParent(net);
            }
            net->VpiParent(defn);
            for (auto io : *ios) {
              if (io->VpiName() == inputname) {
                io->Expr(net);
                net->VpiName(io->VpiName());
                io->VpiDirection(vpiInput);
                break;
              }
            }
          }
          Identifier = fC->Sibling(Identifier);
        }
        break;
      }
      case VObjectType::paCombinational_entry: {
        NodeId Level_input_list = fC->Child(id);
        NodeId Output_symbol = fC->Sibling(Level_input_list);
        NodeId Level_symbol = fC->Child(Level_input_list);
        checkUdpEntrySymbol(defn, fC, Output_symbol, "output");
        std::string ventry = "STRING:";
        uint32_t nb = 0;
        while (Level_symbol) {
          NodeId Symbol = fC->Child(Level_symbol);
          uint32_t nbSymb = 0;
          if (fC->Type(Symbol) == VObjectType::paQMARK) {
            ventry += "? ";
            nbSymb = 1;
          } else if (fC->Type(Symbol) == VObjectType::paBinOp_Mult) {
            ventry += "* ";
            nbSymb = 1;
          } else {
            const std::string_view symb = fC->SymName(Symbol);
            nbSymb = symb.size();
            std::string symbols;
            for (uint32_t i = 0; i < nbSymb; i++) {
              char s = symb[i];
              symbols += s + std::string(" ");
            }
            ventry += symbols;
          }
          Level_symbol = fC->Sibling(Level_symbol);
          nb = nb + nbSymb;
        }
        checkUdpEntryInputs(defn, fC, Level_input_list, nb);
        ventry += ": ";
        NodeId Symbol = fC->Child(Output_symbol);
        ventry += fC->SymName(Symbol);
        UHDM::VectorOftable_entry* entries = defn->Table_entrys();
        if (entries == nullptr) {
          defn->Table_entrys(s.MakeTable_entryVec());
          entries = defn->Table_entrys();
        }
        UHDM::table_entry* entry = s.MakeTable_entry();
        entry->VpiParent(defn);
        entry->VpiValue(ventry);
        entry->VpiSize(nb);
        fC->populateCoreMembers(Level_input_list, Level_input_list, entry);
        entries->push_back(entry);
        break;
      }
      case VObjectType::paSequential_entry: {
        NodeId Seq_input_list = fC->Child(id);
        NodeId Level_input_list = fC->Child(Seq_input_list);
        NodeId Current_state = fC->Sibling(Seq_input_list);
        NodeId Next_state = fC->Sibling(Current_state);
        checkUdpEntrySymbol(defn, fC, Current_state, "current state");
        checkUdpEntrySymbol(defn, fC, Next_state, "next state");
        std::string ventry = "STRING:";
        uint32_t nb = 0;
        NodeId Level_symbol = fC->Child(Level_input_list);
        while (Level_symbol) {
          if (fC->Type(Level_symbol) == VObjectType::paEdge_indicator) {
            NodeId Level_Symbol = fC->Child(Level_symbol);
            while (Level_Symbol) {
              NodeId Symbol = fC->Child(Level_Symbol);
              if (fC->Type(Symbol) == VObjectType::paQMARK) {
                ventry += "?";
              } else if (fC->Type(Symbol) == VObjectType::paBinOp_Mult) {
                ventry += "* ";
              } else {
                const std::string_view symb = fC->SymName(Symbol);
                ventry += symb;
              }
              Level_Symbol = fC->Sibling(Level_Symbol);
            }
            ventry += " ";
            nb++;
          } else {
            NodeId Symbol = fC->Child(Level_symbol);

            uint32_t nbSymb = 0;
            if (fC->Type(Symbol) == VObjectType::paQMARK) {
              ventry += "? ";
              nbSymb = 1;
            } else if (fC->Type(Symbol) == VObjectType::paBinOp_Mult) {
              ventry += "* ";
              nbSymb = 1;
            } else {
              const std::string_view symb = fC->SymName(Symbol);
              nbSymb = symb.size();
              std::string symbols;
              for (uint32_t i = 0; i < nbSymb; i++) {
                char s = symb[i];
                symbols += s + std::string(" ");
              }
              ventry += symbols;
            }
            nb = nb + nbSymb;
          }
          Level_symbol = fC->Sibling(Level_symbol);
        }
        checkUdpEntryInputs(defn, fC, Seq_input_list, nb);
        ventry += ": ";
        NodeId Symbol = fC->Child(Current_state);

        if (fC->Type(Symbol) == VObjectType::paQMARK) {
          ventry += "? ";
        } else if (fC->Type(Symbol) == VObjectType::paBinOp_Mult) {
          ventry += "* ";
        } else {
          const std::string_view symb = fC->SymName(Symbol);
          uint32_t nbSymb = symb.size();
          std::string symbols;
          for (uint32_t i = 0; i < nbSymb; i++) {
            char s = symb[i];
            symbols += s + std::string(" ");
          }
          ventry += symbols;
        }

        ventry += ": ";
        Symbol = fC->Child(Next_state);

        if (fC->Type(Symbol) == VObjectType::paOutput_symbol) {
          Symbol = fC->Child(Symbol);
          const std::string_view symb = fC->SymName(Symbol);
          uint32_t nbSymb = symb.size();
          std::string symbols;
          for (uint32_t i = 0; i < nbSymb; i++) {
            char s = symb[i];
            symbols += s + std::string(" ");
          }
          ventry += symbols;
        } else {
          ventry += "-";
        }

        UHDM::VectorOftable_entry* entries = defn->Table_entrys();
        if (entries == nullptr) {
          defn->Table_entrys(s.MakeTable_entryVec());
          entries = defn->Table_entrys();
        }
        UHDM::table_entry* entry = s.MakeTable_entry();
        entry->VpiParent(defn);
        entry->VpiValue(ventry);
        entry->VpiSize(nb);
        fC->populateCoreMembers(Level_input_list, Level_input_list, entry);
        entries->push_back(entry);
        break;
      }
      case VObjectType::paUdp_initial_statement: {
        NodeId Identifier = fC->Child(id);
        NodeId Value = fC->Sibling(Identifier);
        UHDM::initial* init = s.MakeInitial();
        fC->populateCoreMembers(id, id, init);
        init->VpiParent(defn);
        defn->Initial(init);
        UHDM::assignment* assign_stmt = s.MakeAssignment();
        init->Stmt(assign_stmt);
        UHDM::ref_obj* ref = s.MakeRef_obj();
        ref->VpiName(fC->SymName(Identifier));
        ref->VpiParent(assign_stmt);
        fC->populateCoreMembers(Identifier, Identifier, ref);
        assign_stmt->Lhs(ref);
        fC->populateCoreMembers(id, id, assign_stmt);
        assign_stmt->VpiParent(init);
        UHDM::constant* c = s.MakeConstant();
        assign_stmt->Rhs(c);
        std::string val = StrCat("UINT:", fC->SymName(Value));
        c->VpiValue(val);
        c->VpiDecompile(fC->SymName(Value));
        c->VpiSize(64);
        c->VpiConstType(vpiUIntConst);
        c->VpiParent(assign_stmt);
        fC->populateCoreMembers(Value, Value, c);
        break;
      }
      default:
        break;
    }
    if (current.m_sibling) stack.push(current.m_sibling);
    if (current.m_child) stack.push(current.m_child);
  }

  return true;
}

void CompileModule::addInstantiation_(const FileContent* fC, NodeId id) {
  std::pair<std::vector<UHDM::module_array*>, std::vector<UHDM::ref_module*>>
      result = m_helper.compileInstantiation(m_module, fC, m_compileDesign, id,
                                             m_instance);
  if (!result.first.empty()) {
    auto subModuleArrays = m_module->getModuleArrays();
    if (subModuleArrays == nullptr) {
      subModuleArrays = m_compileDesign->getSerializer().MakeModule_arrayVec();
      m_module->setModuleArrays(subModuleArrays);
    }
    for (auto mod : result.first) subModuleArrays->push_back(mod);
  }
  if (!result.second.empty()) {
    auto subModules = m_module->getRefModules();
    if (subModules == nullptr) {
      subModules = m_compileDesign->getSerializer().MakeRef_moduleVec();
      m_module->setRefModules(subModules);
    }
    for (auto mod : result.second) subModules->push_back(mod);
  }
}

bool CompileModule::collectModuleObjects_(CollectType collectType) {
  std::vector<VObjectType> stopPoints = {
      VObjectType::paConditional_generate_construct,
      VObjectType::paGenerate_module_conditional_statement,
      VObjectType::paLoop_generate_construct,
      VObjectType::paGenerate_module_loop_statement,
      VObjectType::paPar_block,
      VObjectType::paSeq_block,
      VObjectType::paModule_declaration,
      VObjectType::paClass_declaration,
      VObjectType::paInterface_class_declaration,
      VObjectType::paFunction_body_declaration,
      VObjectType::paTask_body_declaration};
  if (collectType == CollectType::GENERATE_REGIONS) {
    if (m_instance != nullptr) {
      stopPoints.push_back(VObjectType::paGenerate_region);
    }
  } else {
    stopPoints.push_back(VObjectType::paGenerate_region);
  }

  for (uint32_t i = 0; i < m_module->m_fileContents.size(); i++) {
    const FileContent* fC = m_module->m_fileContents[i];
    VObject current = fC->Object(m_module->m_nodeIds[i]);
    NodeId id = current.m_child;

    NodeId endOfBlockId;
    if (m_module->getGenBlockId()) {
      id = m_module->getGenBlockId();
      endOfBlockId = id;
      while (endOfBlockId) {
        VObjectType type = fC->Type(endOfBlockId);
        if (type == VObjectType::paEND) break;
        if (type == VObjectType::paELSE) break;
        endOfBlockId = fC->Sibling(endOfBlockId);
      }
      if (!endOfBlockId) endOfBlockId = fC->Sibling(m_module->getGenBlockId());
    }
    if (!id) id = current.m_sibling;
    if (!id) return false;

    if (collectType == CollectType::FUNCTION) {
      // Package imports
      std::vector<FileCNodeId> pack_imports;
      // - Local file imports
      for (auto import : fC->getObjects(VObjectType::paPackage_import_item)) {
        pack_imports.push_back(import);
      }

      for (auto pack_import : pack_imports) {
        const FileContent* pack_fC = pack_import.fC;
        NodeId pack_id = pack_import.nodeId;
        m_helper.importPackage(m_module, m_design, pack_fC, pack_id,
                               m_compileDesign);
      }
    }
    NodeId ParameterPortListId;
    std::stack<NodeId> stack;
    stack.push(id);
    VObjectType port_direction = VObjectType::slNoType;
    NodeId startId = id;
    while (!stack.empty()) {
      id = stack.top();
      if (endOfBlockId && (id == endOfBlockId)) {
        break;
      }
      if (ParameterPortListId && (id == ParameterPortListId)) {
        ParameterPortListId = InvalidNodeId;
      }
      stack.pop();
      current = fC->Object(id);
      VObjectType type = fC->Type(id);
      bool skipChildren = false;
      switch (type) {
        case VObjectType::paPackage_import_item: {
          if (collectType != CollectType::FUNCTION) break;
          m_helper.importPackage(m_module, m_design, fC, id, m_compileDesign);
          m_helper.compileImportDeclaration(m_module, fC, id, m_compileDesign);
          break;
        }
        case VObjectType::paAnsi_port_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compileAnsiPortDeclaration(m_module, fC, id, port_direction,
                                              m_attributes);
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paPort: {
          if (fC->Child(id)) {
            m_hasNonNullPort = true;
          }
          if (collectType == CollectType::FUNCTION) m_nbPorts++;
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compilePortDeclaration(m_module, fC, id, m_compileDesign,
                                          port_direction,
                                          m_hasNonNullPort || (m_nbPorts > 1));
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paElaboration_system_task: {
          if (collectType != CollectType::FUNCTION) break;
          m_helper.elaborationSystemTask(m_module, fC, id, m_compileDesign);
          break;
        }
        case VObjectType::paInput_declaration:
        case VObjectType::paOutput_declaration:
        case VObjectType::paInout_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compilePortDeclaration(m_module, fC, id, m_compileDesign,
                                          port_direction, m_hasNonNullPort);
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paClocking_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          compileClockingBlock_(fC, id);
          break;
        }
        case VObjectType::paNet_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compileNetDeclaration(m_module, fC, id, false,
                                         m_compileDesign, m_attributes);
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paData_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compileDataDeclaration(m_module, fC, id, false,
                                          m_compileDesign, Reduce::No,
                                          m_attributes);
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paAttribute_instance: {
          if (collectType != CollectType::DEFINITION) break;
          m_attributes = m_helper.compileAttributes(m_module, fC, id,
                                                    m_compileDesign, nullptr);
          break;
        }
        case VObjectType::paGenerate_begin_end_block: {
          if (id != startId) skipChildren = true;
          break;
        }
        case VObjectType::paPort_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compilePortDeclaration(m_module, fC, id, m_compileDesign,
                                          port_direction, m_hasNonNullPort);
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paContinuous_assign: {
          if (collectType != CollectType::OTHER) break;
          std::vector<UHDM::cont_assign*> assigns =
              m_helper.compileContinuousAssignment(m_module, fC, fC->Child(id),
                                                   m_compileDesign, m_instance);
          if (m_module->getContAssigns() == nullptr) {
            m_module->setContAssigns(
                m_compileDesign->getSerializer().MakeCont_assignVec());
          }
          for (auto assign : assigns) {
            m_module->getContAssigns()->push_back(assign);
          }
          break;
        }
        case VObjectType::paProperty_declaration: {
          if (collectType != CollectType::OTHER) break;
          UHDM::property_decl* decl = m_helper.compilePropertyDeclaration(
              m_module, fC, fC->Child(id), m_compileDesign, nullptr,
              m_instance);
          m_module->addPropertyDecl(decl);
          break;
        }
        case VObjectType::paSequence_declaration: {
          if (collectType != CollectType::OTHER) break;
          UHDM::sequence_decl* decl = m_helper.compileSequenceDeclaration(
              m_module, fC, fC->Child(id), m_compileDesign, nullptr,
              m_instance);
          m_module->addSequenceDecl(decl);
          break;
        }
        case VObjectType::paAlways_construct: {
          if (collectType != CollectType::OTHER) break;
          UHDM::always* always = m_helper.compileAlwaysBlock(
              m_module, fC, id, m_compileDesign, m_instance);
          UHDM::VectorOfprocess_stmt* processes = m_module->getProcesses();
          if (processes == nullptr) {
            m_module->setProcesses(
                m_compileDesign->getSerializer().MakeProcess_stmtVec());
            processes = m_module->getProcesses();
          }
          processes->push_back(always);
          break;
        }
        case VObjectType::paParameter_port_list: {
          if (collectType != CollectType::DEFINITION) break;
          ParameterPortListId = id;
          NodeId list_of_param_assignments = fC->Child(id);
          while (list_of_param_assignments) {
            NodeId item = list_of_param_assignments;
            // `#(parameter int W = 0, type addr_t = logic [W-1:0])`: the
            // second item continues the parameter list with a bare `type`
            // (parameter_port_declaration : TYPE list_of_type_assignments).
            // The TYPE keyword leaves no node, so the item arrives as
            // Parameter_port_declaration -> List_of_type_assignments and,
            // handed over whole, took the VALUE-parameter path: `addr_t`
            // became a net, the elaborated instance had no type parameter
            // at all, and every port typed by it measured 1 bit (PULP
            // axi_modify_address_intf's mst_aw/ar_addr_i).  Route it
            // through the type-parameter path like paParameter_declaration.
            if (fC->Type(item) == VObjectType::paParameter_port_declaration) {
              NodeId sub = fC->Child(item);
              if (fC->Type(sub) == VObjectType::paList_of_type_assignments)
                item = sub;
            }
            m_helper.compileParameterDeclaration(
                m_module, fC, item, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, false,
                m_instance, false, false);
            list_of_param_assignments = fC->Sibling(list_of_param_assignments);
          }
          break;
        }
        case VObjectType::paParameter_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          checkSpecparamUse_(fC, id);

          NodeId list_of_type_assignments = fC->Child(id);
          if (fC->Type(list_of_type_assignments) ==
                  VObjectType::paList_of_type_assignments ||
              fC->Type(list_of_type_assignments) == VObjectType::paTYPE) {
            // Type param
            m_helper.compileParameterDeclaration(
                m_module, fC, list_of_type_assignments, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, false,
                m_instance, ParameterPortListId, false);

          } else {
            m_helper.compileParameterDeclaration(
                m_module, fC, id, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, false,
                m_instance, ParameterPortListId, false);
          }
          break;
        }
        case VObjectType::paSpecparam_declaration: {
          // `specparam d = 1;` (LRM 6.20.5), in the module or a specify
          // block: a constant like a localparam, which nothing may override.
          if (collectType != CollectType::DEFINITION) break;
          NodeId list = fC->Child(id);
          while (list &&
                 fC->Type(list) != VObjectType::paList_of_specparam_assignments)
            list = fC->Sibling(list);
          if (list) {
            for (NodeId a = fC->Child(list); a; a = fC->Sibling(a)) {
              if (fC->Type(a) != VObjectType::paSpecparam_assignment) continue;
              if (NodeId nm = fC->Child(a))
                if (fC->Type(nm) == VObjectType::slStringConst)
                  m_specparams.emplace(fC->SymName(nm));
            }
            m_helper.compileParameterDeclaration(
                m_module, fC, list, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, true,
                m_instance, false, false);
          }
          break;
        }
        case VObjectType::paLocal_parameter_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          checkSpecparamUse_(fC, id);
          NodeId list_of_type_assignments = fC->Child(id);
          if (fC->Type(list_of_type_assignments) ==
                  VObjectType::paList_of_type_assignments ||
              fC->Type(list_of_type_assignments) == VObjectType::paTYPE) {
            // Type param
            m_helper.compileParameterDeclaration(
                m_module, fC, list_of_type_assignments, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, true,
                m_instance, ParameterPortListId, false);

          } else {
            m_helper.compileParameterDeclaration(
                m_module, fC, id, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, true,
                m_instance, ParameterPortListId, false);
          }
          break;
        }
        case VObjectType::paTask_declaration: {
          // Called twice, placeholder first, then definition
          if (collectType == CollectType::OTHER) break;
          m_helper.compileTask(m_module, fC, id, m_compileDesign, Reduce::No,
                               m_instance, false);
          break;
        }
        case VObjectType::paFunction_declaration: {
          // Called twice, placeholder first, then definition
          if (collectType == CollectType::OTHER) break;
          m_helper.compileFunction(m_module, fC, id, m_compileDesign,
                                   Reduce::No, m_instance, false);
          break;
        }
        case VObjectType::paDpi_import_export: {
          if (collectType != CollectType::FUNCTION) break;
          NodeId Import = fC->Child(id);
          NodeId StringLiteral = fC->Sibling(Import);
          NodeId Context_keyword = fC->Sibling(StringLiteral);
          NodeId Task_prototype;
          if (fC->Type(Context_keyword) == VObjectType::paContext_keyword)
            Task_prototype = fC->Sibling(Context_keyword);
          else
            Task_prototype = Context_keyword;
          if (fC->Type(Task_prototype) == VObjectType::paTask_prototype) {
            Task* task = m_helper.compileTaskPrototype(m_module, fC, id,
                                                       m_compileDesign);
            m_module->insertTask(task);
          } else {
            Function* func = m_helper.compileFunctionPrototype(m_module, fC, id,
                                                               m_compileDesign);
            m_module->insertFunction(func);
          }
          break;
        }
        case VObjectType::paAssertion_item: {
          if (collectType != CollectType::OTHER) break;
          m_helper.compileAssertionItem(m_module, fC, id, m_compileDesign);
          break;
        }
        case VObjectType::paClass_declaration:
        case VObjectType::paInterface_class_declaration: {
          if (collectType != CollectType::OTHER) break;
          NodeId nameId = fC->Child(id);
          if (fC->Type(nameId) == VObjectType::paVIRTUAL ||
              fC->Type(nameId) == VObjectType::paINTERFACE) {
            nameId = fC->Sibling(nameId);
          }
          const std::string_view name = fC->SymName(nameId);
          FileCNodeId fnid(fC, nameId);
          m_module->addObject(type, fnid);

          std::string completeName = StrCat(m_module->getName(), "::", name);

          DesignComponent* comp = fC->getComponentDefinition(completeName);

          m_module->addNamedObject(name, fnid, comp);
          break;
        }
        case VObjectType::paClass_constructor_declaration: {
          if (collectType != CollectType::OTHER) break;
          m_helper.compileClassConstructorDeclaration(m_module, fC, id,
                                                      m_compileDesign);
          break;
        }
        case VObjectType::paBind_directive: {
          skipChildren = true;
          if (collectType != CollectType::OTHER) break;
          m_helper.compileBindStmt(m_module, fC, id, m_compileDesign,
                                   m_instance);
          break;
        }
        case VObjectType::paLet_declaration: {
          if (collectType != CollectType::FUNCTION) break;
          m_helper.compileLetDeclaration(m_module, fC, id, m_compileDesign);
          break;
        }
        case VObjectType::paParam_assignment:
        case VObjectType::paHierarchical_instance:
        case VObjectType::paUdp_instance:
        case VObjectType::paGate_instantiation:
        case VObjectType::paPar_block:
        case VObjectType::paSeq_block:
        case VObjectType::paDefparam_assignment: {
          if (collectType != CollectType::OTHER) break;
          FileCNodeId fnid(fC, id);
          m_module->addObject(type, fnid);
          break;
        }
        case VObjectType::paUdp_instantiation: {
          if (collectType != CollectType::OTHER) break;
          // A positional instance of a VHDL entity: not a primitive.
          if (NodeId defName = fC->Child(id);
              defName && fC->Type(defName) == VObjectType::slStringConst &&
              m_compileDesign->getCompiler()->isVhdlEntity(
                  fC->SymName(defName))) {
            addInstantiation_(fC, id);
            FileCNodeId fnid(fC, id);
            m_module->addObject(type, fnid);
            break;
          }
          FileCNodeId fnid(fC, id);
          m_module->addObject(type, fnid);
          m_helper.compileUdpInstantiation(m_module, fC, m_compileDesign, id,
                                           m_instance);
          break;
        }
        // Every gate and switch instance, as the elaborated tree has them:
        // only the n-input and n-output gates were in the module.
        case VObjectType::paCmos_switch_instance:
        case VObjectType::paEnable_gate_instance:
        case VObjectType::paMos_switch_instance:
        case VObjectType::paN_input_gate_instance:
        case VObjectType::paN_output_gate_instance:
        case VObjectType::paPass_enable_switch_instance:
        case VObjectType::paPass_switch_instance:
        case VObjectType::paPull_gate_instance: {
          if (collectType != CollectType::OTHER) break;
          FileCNodeId fnid(fC, id);
          m_module->addObject(type, fnid);
          m_helper.compileGateInstantiation(m_module, fC, m_compileDesign, id,
                                            m_instance);
          break;
        }
        case VObjectType::paInterface_instantiation:
        case VObjectType::paModule_instantiation:
        case VObjectType::paProgram_instantiation: {
          if (collectType != CollectType::OTHER) break;
          addInstantiation_(fC, id);
          FileCNodeId fnid(fC, id);
          m_module->addObject(type, fnid);
          break;
        }
        case VObjectType::paInitial_construct: {
          if (collectType != CollectType::OTHER) break;
          UHDM::initial* init =
              m_helper.compileInitialBlock(m_module, fC, id, m_compileDesign);
          UHDM::VectorOfprocess_stmt* processes = m_module->getProcesses();
          if (processes == nullptr) {
            m_module->setProcesses(
                m_compileDesign->getSerializer().MakeProcess_stmtVec());
            processes = m_module->getProcesses();
          }
          processes->push_back(init);
          break;
        }
        case VObjectType::paFinal_construct: {
          if (collectType != CollectType::OTHER) break;
          UHDM::final_stmt* final =
              m_helper.compileFinalBlock(m_module, fC, id, m_compileDesign);
          UHDM::VectorOfprocess_stmt* processes = m_module->getProcesses();
          if (processes == nullptr) {
            m_module->setProcesses(
                m_compileDesign->getSerializer().MakeProcess_stmtVec());
            processes = m_module->getProcesses();
          }
          processes->push_back(final);
          break;
        }
        case VObjectType::slStringConst: {
          if (collectType != CollectType::DEFINITION) break;
          NodeId sibling = fC->Sibling(id);
          if (!sibling) {
            if (fC->Type(fC->Parent(id)) != VObjectType::paModule_declaration)
              break;
            const std::string_view endLabel = fC->SymName(id);
            m_module->setEndLabel(endLabel);
            std::string_view moduleName = m_module->getName();
            moduleName = StringUtils::ltrim_until(moduleName, '@');
            moduleName = StringUtils::ltrim_until(moduleName, ':');
            moduleName = StringUtils::ltrim_until(moduleName, ':');
            if (endLabel != moduleName) {
              Location loc(fC->getFileId(m_module->getNodeIds()[0]),
                           fC->Line(m_module->getNodeIds()[0]),
                           fC->Column(m_module->getNodeIds()[0]),
                           m_compileDesign->getCompiler()
                               ->getSymbolTable()
                               ->registerSymbol(moduleName));
              Location loc2(fC->getFileId(id), fC->Line(id), fC->Column(id),
                            m_compileDesign->getCompiler()
                                ->getSymbolTable()
                                ->registerSymbol(endLabel));
              Error err(ErrorDefinition::COMP_UNMATCHED_LABEL, loc, loc2);
              m_compileDesign->getCompiler()->getErrorContainer()->addError(
                  err);
            }
          }
          break;
        }
        case VObjectType::paGenerate_region:
        case VObjectType::paLoop_generate_construct:
        case VObjectType::paConditional_generate_construct:
        case VObjectType::paGenerate_module_conditional_statement:
        case VObjectType::paGenerate_module_loop_statement: {
          // The CONDITION of a generate `if` is a constant expression; its
          // body may use a specparam (a delay), so only the condition.
          if (collectType == CollectType::DEFINITION &&
              type == VObjectType::paConditional_generate_construct) {
            NodeId ifc = fC->Child(id);
            if (fC->Type(ifc) == VObjectType::paIf_generate_construct) {
              for (NodeId c = fC->Child(ifc); c; c = fC->Sibling(c)) {
                if (fC->Type(c) != VObjectType::paConstant_expression) continue;
                checkSpecparamUse_(fC, c);
                break;
              }
            }
          }
          if (collectType != CollectType::OTHER) break;
          FileCNodeId fnid(fC, id);
          m_module->addObject(type, fnid);
          if (m_instance) break;
          UHDM::VectorOfgen_stmt* stmts =
              m_helper.compileGenStmt(m_module, fC, m_compileDesign, id);
          if (m_module->getGenStmts() == nullptr) {
            m_module->setGenStmts(
                m_compileDesign->getSerializer().MakeGen_stmtVec());
          }
          for (auto st : *stmts) {
            m_module->getGenStmts()->push_back(st);
          }
          break;
        }
        default:
          break;
      }

      if (current.m_sibling) stack.push(current.m_sibling);
      if (current.m_child && (!skipChildren)) {
        if (!stopPoints.empty()) {
          bool stop = false;
          for (auto t : stopPoints) {
            if (t == current.m_type) {
              stop = true;
              break;
            }
          }
          if (!stop)
            if (current.m_child) stack.push(current.m_child);
        } else {
          if (current.m_child) stack.push(current.m_child);
        }
      }
    }
  }
  if (collectType == CollectType::DEFINITION) {
    for (Signal* port : m_module->getPorts()) {
      bool found = false;
      for (Signal* sig : m_module->getSignals()) {
        if (sig->getName() == port->getName()) {
          found = true;
          break;
        }
      }
      if (found == false) {
        m_module->getSignals().push_back(port);
      }
    }
  }

  return true;
}

bool CompileModule::collectInterfaceObjects_(CollectType collectType) {
  std::vector<VObjectType> stopPoints = {
      VObjectType::paConditional_generate_construct,
      VObjectType::paGenerate_module_conditional_statement,
      VObjectType::paGenerate_interface_conditional_statement,
      VObjectType::paLoop_generate_construct,
      VObjectType::paGenerate_module_loop_statement,
      VObjectType::paGenerate_interface_loop_statement,
      VObjectType::paPar_block,
      VObjectType::paSeq_block,
      VObjectType::paModule_declaration,
      VObjectType::paInterface_declaration,
      VObjectType::paClass_declaration,
      VObjectType::paInterface_class_declaration,
      VObjectType::paFunction_body_declaration,
      VObjectType::paTask_body_declaration};
  if (collectType == CollectType::GENERATE_REGIONS) {
    if (m_instance != nullptr) {
      stopPoints.push_back(VObjectType::paGenerate_region);
    }
  } else {
    stopPoints.push_back(VObjectType::paGenerate_region);
  }
  for (uint32_t i = 0; i < m_module->m_fileContents.size(); i++) {
    const FileContent* fC = m_module->m_fileContents[i];
    VObject current = fC->Object(m_module->m_nodeIds[i]);
    NodeId id = current.m_child;
    if (!id) id = current.m_sibling;
    if (!id) return false;

    if (collectType == CollectType::FUNCTION) {
      // Package imports
      std::vector<FileCNodeId> pack_imports;
      // - Local file imports
      for (auto import : fC->getObjects(VObjectType::paPackage_import_item)) {
        pack_imports.push_back(import);
      }

      for (auto pack_import : pack_imports) {
        const FileContent* pack_fC = pack_import.fC;
        NodeId pack_id = pack_import.nodeId;
        m_helper.importPackage(m_module, m_design, pack_fC, pack_id,
                               m_compileDesign);
      }
    }
    NodeId ParameterPortListId;
    std::stack<NodeId> stack;
    stack.push(id);
    VObjectType port_direction = VObjectType::slNoType;
    NodeId startId = id;
    while (!stack.empty()) {
      id = stack.top();
      if (ParameterPortListId && (id == ParameterPortListId)) {
        ParameterPortListId = InvalidNodeId;
      }
      stack.pop();
      current = fC->Object(id);
      VObjectType type = fC->Type(id);
      bool skipChildren = false;
      switch (type) {
        case VObjectType::paPackage_import_item: {
          if (collectType != CollectType::FUNCTION) break;
          m_helper.importPackage(m_module, m_design, fC, id, m_compileDesign);
          m_helper.compileImportDeclaration(m_module, fC, id, m_compileDesign);
          break;
        }
        case VObjectType::paParameter_port_list: {
          if (collectType != CollectType::DEFINITION) break;
          ParameterPortListId = id;
          NodeId list_of_param_assignments = fC->Child(id);
          while (list_of_param_assignments) {
            m_helper.compileParameterDeclaration(
                m_module, fC, list_of_param_assignments, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, false,
                m_instance, false, false);
            list_of_param_assignments = fC->Sibling(list_of_param_assignments);
          }
          break;
        }
        case VObjectType::paPort_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compilePortDeclaration(m_module, fC, id, m_compileDesign,
                                          port_direction, m_hasNonNullPort);
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paAnsi_port_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compileAnsiPortDeclaration(m_module, fC, id, port_direction,
                                              m_attributes);
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paNet_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compileNetDeclaration(m_module, fC, id, true,
                                         m_compileDesign, m_attributes);
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paGenerate_begin_end_block: {
          if (id != startId) skipChildren = true;
          break;
        }
        case VObjectType::paData_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          m_helper.compileDataDeclaration(m_module, fC, id, true,
                                          m_compileDesign, Reduce::No,
                                          m_attributes);
          m_attributes = nullptr;
          break;
        }
        case VObjectType::paAttribute_instance: {
          if (collectType != CollectType::DEFINITION) break;
          m_attributes = m_helper.compileAttributes(m_module, fC, id,
                                                    m_compileDesign, nullptr);
          break;
        }
        case VObjectType::paContinuous_assign: {
          if (collectType != CollectType::OTHER) break;
          std::vector<UHDM::cont_assign*> assigns =
              m_helper.compileContinuousAssignment(m_module, fC, fC->Child(id),
                                                   m_compileDesign, m_instance);
          if (m_module->getContAssigns() == nullptr) {
            m_module->setContAssigns(
                m_compileDesign->getSerializer().MakeCont_assignVec());
          }
          for (auto assign : assigns) {
            m_module->getContAssigns()->push_back(assign);
          }
          break;
        }
        case VObjectType::paAlways_construct: {
          if (collectType != CollectType::OTHER) break;
          UHDM::always* always = m_helper.compileAlwaysBlock(
              m_module, fC, id, m_compileDesign, m_instance);
          UHDM::VectorOfprocess_stmt* processes = m_module->getProcesses();
          if (processes == nullptr) {
            m_module->setProcesses(
                m_compileDesign->getSerializer().MakeProcess_stmtVec());
            processes = m_module->getProcesses();
          }
          processes->push_back(always);
          break;
        }
        case VObjectType::paTask_declaration: {
          if (collectType != CollectType::FUNCTION) break;
          m_helper.compileTask(m_module, fC, id, m_compileDesign, Reduce::No,
                               m_instance, false);
          break;
        }
        case VObjectType::paFunction_declaration: {
          if (collectType != CollectType::FUNCTION) break;
          m_helper.compileFunction(m_module, fC, id, m_compileDesign,
                                   Reduce::No, m_instance, false);
          break;
        }
        case VObjectType::paDpi_import_export: {
          if (collectType != CollectType::FUNCTION) break;
          Function* func = m_helper.compileFunctionPrototype(m_module, fC, id,
                                                             m_compileDesign);
          m_module->insertFunction(func);
          break;
        }
        case VObjectType::paAssertion_item: {
          if (collectType != CollectType::OTHER) break;
          m_helper.compileAssertionItem(m_module, fC, id, m_compileDesign);
          break;
        }
        case VObjectType::paElaboration_system_task: {
          if (collectType != CollectType::FUNCTION) break;
          m_helper.elaborationSystemTask(m_module, fC, id, m_compileDesign);
          break;
        }
        case VObjectType::paInterface_instantiation:
        case VObjectType::paModule_instantiation:
        case VObjectType::paProgram_instantiation: {
          if (collectType != CollectType::OTHER) break;
          std::pair<std::vector<UHDM::module_array*>,
                    std::vector<UHDM::ref_module*>>
              result = m_helper.compileInstantiation(
                  m_module, fC, m_compileDesign, id, m_instance);
          if (!result.first.empty()) {
            auto subModuleArrays = m_module->getModuleArrays();
            if (subModuleArrays == nullptr) {
              subModuleArrays =
                  m_compileDesign->getSerializer().MakeModule_arrayVec();
              m_module->setModuleArrays(subModuleArrays);
            }
            for (auto mod : result.first) {
              subModuleArrays->push_back(mod);
            }
          }
          if (!result.second.empty()) {
            auto subModules = m_module->getRefModules();
            if (subModules == nullptr) {
              subModules = m_compileDesign->getSerializer().MakeRef_moduleVec();
              m_module->setRefModules(subModules);
            }
            for (auto mod : result.second) {
              subModules->push_back(mod);
            }
          }
          FileCNodeId fnid(fC, id);
          m_module->addObject(type, fnid);
          break;
        }
        case VObjectType::paClocking_declaration:
          if (collectType != CollectType::OTHER) break;
          compileClockingBlock_(fC, id);
          break;
        case VObjectType::paGenerate_interface_item: {
          if (collectType != CollectType::OTHER) break;
          // TODO: rewrite this rough implementation
          VObjectTypeUnorderedSet types = {VObjectType::paModport_item};
          std::vector<NodeId> items = fC->sl_collect_all(id, types);
          for (auto nodeId : items) {
            Location loc(fC->getFileId(nodeId), fC->Line(nodeId),
                         fC->Column(nodeId));
            Error err(ErrorDefinition::COMP_NO_MODPORT_IN_GENERATE, loc);
            m_errors->addError(err);
          }
          break;
        }
        case VObjectType::paProperty_declaration: {
          if (collectType != CollectType::OTHER) break;
          UHDM::property_decl* decl = m_helper.compilePropertyDeclaration(
              m_module, fC, fC->Child(id), m_compileDesign, nullptr,
              m_instance);
          m_module->addPropertyDecl(decl);
          break;
        }
        case VObjectType::paSequence_declaration: {
          if (collectType != CollectType::OTHER) break;
          UHDM::sequence_decl* decl = m_helper.compileSequenceDeclaration(
              m_module, fC, fC->Child(id), m_compileDesign, nullptr,
              m_instance);
          m_module->addSequenceDecl(decl);
          break;
        }
        case VObjectType::paModport_item:
          if (collectType != CollectType::OTHER) break;
          /*
           n<tb> u<45> t<StringConst> p<56> s<50> l<43>
           n<> u<46> t<PortDir_Inp> p<49> s<48> l<43>
           n<clk> u<47> t<StringConst> p<48> l<43>
           n<> u<48> t<Modport_simple_port> p<49> c<47> l<43>
           n<> u<49> t<Modport_simple_ports_declaration> p<50> c<46> l<43>
           n<> u<50> t<Modport_ports_declaration> p<56> c<49> s<55> l<43>
           n<> u<51> t<PortDir_Out> p<54> s<53> l<43>
           n<reset> u<52> t<StringConst> p<53> l<43>
           n<> u<53> t<Modport_simple_port> p<54> c<52> l<43>
           n<> u<54> t<Modport_simple_ports_declaration> p<55> c<51> l<43>
           n<> u<55> t<Modport_ports_declaration> p<56> c<54> l<43>
           n<> u<56> t<Modport_item> p<57> c<45> l<43>
           */
          {
            NodeId modportname = fC->Child(id);
            const std::string_view modportsymb = fC->SymName(modportname);
            NodeId modport_ports_declaration = fC->Sibling(modportname);
            VObjectType port_direction_type = VObjectType::slNoType;
            while (modport_ports_declaration) {
              NodeId port_declaration = fC->Child(modport_ports_declaration);
              // modport_ports_declaration allows leading attribute_instance
              // nodes; skip them before classifying, as done for UDP port
              // declarations above.
              while (fC->Type(port_declaration) ==
                     VObjectType::paAttribute_instance)
                port_declaration = fC->Sibling(port_declaration);
              VObjectType port_declaration_type = fC->Type(port_declaration);
              if (port_declaration_type ==
                  VObjectType::paModport_simple_ports_declaration) {
                NodeId port_direction = fC->Child(port_declaration);
                port_direction_type = fC->Type(port_direction);
                NodeId modport_simple_port = fC->Sibling(port_direction);
                while (modport_simple_port) {
                  NodeId simple_port_name = fC->Child(modport_simple_port);
                  SymbolId port_symbol = fC->Name(simple_port_name);
                  bool port_exists = false;
                  for (auto& port : m_module->m_signals) {
                    if (port->getFileContent()->Name(port->getNodeId()) ==
                        port_symbol) {
                      port_exists = true;
                      break;
                    }
                  }
                  NodeId Expression = fC->Sibling(simple_port_name);
                  if (!Expression) {
                    // If expression is not null, we cannot conclude here
                    if (!port_exists) {
                      Location loc(fC->getFileId(simple_port_name),
                                   fC->Line(simple_port_name),
                                   fC->Column(simple_port_name),
                                   m_symbols->registerSymbol(
                                       fC->SymName(simple_port_name)));
                      Error err(ErrorDefinition::COMP_MODPORT_UNDEFINED_PORT,
                                loc);
                      m_errors->addError(err);
                    }
                  }
                  Signal signal(fC, simple_port_name,
                                VObjectType::paData_type_or_implicit,
                                port_direction_type, InvalidNodeId, false);
                  m_module->insertModPort(modportsymb, signal, modportname);
                  modport_simple_port = fC->Sibling(modport_simple_port);
                }
              } else if (port_declaration_type ==
                         VObjectType::
                             paModport_hierarchical_ports_declaration) {
              } else if (port_declaration_type ==
                         VObjectType::paModport_tf_ports_declaration) {
              } else {
                // CLOCKING
                NodeId clocking_block_name = port_declaration;
                SymbolId clocking_block_symbol =
                    m_symbols->registerSymbol(fC->SymName(clocking_block_name));
                ClockingBlock* cb =
                    m_module->getClockingBlock(clocking_block_symbol);
                if (cb == nullptr) {
                  Location loc(fC->getFileId(clocking_block_name),
                               fC->Line(clocking_block_name),
                               fC->Column(clocking_block_name),
                               clocking_block_symbol);
                  Error err(
                      ErrorDefinition::COMP_MODPORT_UNDEFINED_CLOCKING_BLOCK,
                      loc);
                  m_errors->addError(err);
                } else {
                  m_module->insertModPort(modportsymb, *cb);
                }
              }
              modport_ports_declaration =
                  fC->Sibling(modport_ports_declaration);
            }
          }
          break;
        case VObjectType::paInitial_construct: {
          if (collectType != CollectType::OTHER) break;
          UHDM::initial* init =
              m_helper.compileInitialBlock(m_module, fC, id, m_compileDesign);
          UHDM::VectorOfprocess_stmt* processes = m_module->getProcesses();
          if (processes == nullptr) {
            m_module->setProcesses(
                m_compileDesign->getSerializer().MakeProcess_stmtVec());
            processes = m_module->getProcesses();
          }
          processes->push_back(init);
          break;
        }
        case VObjectType::paFinal_construct: {
          if (collectType != CollectType::OTHER) break;
          UHDM::final_stmt* final =
              m_helper.compileFinalBlock(m_module, fC, id, m_compileDesign);
          UHDM::VectorOfprocess_stmt* processes = m_module->getProcesses();
          if (processes == nullptr) {
            m_module->setProcesses(
                m_compileDesign->getSerializer().MakeProcess_stmtVec());
            processes = m_module->getProcesses();
          }
          processes->push_back(final);
          break;
        }
        case VObjectType::paParameter_declaration: {
          if (collectType != CollectType::DEFINITION) break;

          NodeId list_of_type_assignments = fC->Child(id);
          if (fC->Type(list_of_type_assignments) ==
                  VObjectType::paList_of_type_assignments ||
              fC->Type(list_of_type_assignments) == VObjectType::paTYPE) {
            // Type param
            m_helper.compileParameterDeclaration(
                m_module, fC, list_of_type_assignments, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, false,
                m_instance, ParameterPortListId, false);

          } else {
            m_helper.compileParameterDeclaration(
                m_module, fC, id, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, false,
                m_instance, ParameterPortListId, false);
          }
          break;
        }
        case VObjectType::paSpecparam_declaration: {
          // `specparam d = 1;` (LRM 6.20.5), in the module or a specify
          // block: a constant like a localparam, which nothing may override.
          if (collectType != CollectType::DEFINITION) break;
          NodeId list = fC->Child(id);
          while (list &&
                 fC->Type(list) != VObjectType::paList_of_specparam_assignments)
            list = fC->Sibling(list);
          if (list) {
            m_helper.compileParameterDeclaration(
                m_module, fC, list, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, true,
                m_instance, false, false);
          }
          break;
        }
        case VObjectType::paLocal_parameter_declaration: {
          if (collectType != CollectType::DEFINITION) break;
          NodeId list_of_type_assignments = fC->Child(id);
          if (fC->Type(list_of_type_assignments) ==
                  VObjectType::paList_of_type_assignments ||
              fC->Type(list_of_type_assignments) == VObjectType::paTYPE) {
            // Type param
            m_helper.compileParameterDeclaration(
                m_module, fC, list_of_type_assignments, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, true,
                m_instance, ParameterPortListId, false);

          } else {
            m_helper.compileParameterDeclaration(
                m_module, fC, id, m_compileDesign,
                m_instance != nullptr ? Reduce::Yes : Reduce::No, true,
                m_instance, ParameterPortListId, false);
          }
          break;
        }
        case VObjectType::paBind_directive: {
          if (collectType != CollectType::OTHER) break;
          m_helper.compileBindStmt(m_module, fC, id, m_compileDesign,
                                   m_instance);
          break;
        }
        case VObjectType::paParam_assignment:
        case VObjectType::paDefparam_assignment: {
          if (collectType != CollectType::OTHER) break;
          FileCNodeId fnid(fC, id);
          m_module->addObject(type, fnid);
          break;
        }
        case VObjectType::paLet_declaration: {
          if (collectType != CollectType::FUNCTION) break;
          m_helper.compileLetDeclaration(m_module, fC, id, m_compileDesign);
          break;
        }
        case VObjectType::paENDINTERFACE: {
          if (collectType != CollectType::DEFINITION) break;
          NodeId InterfaceIdentifier = fC->Sibling(id);
          if (InterfaceIdentifier) {
            NodeId label = fC->Child(InterfaceIdentifier);
            const std::string_view endLabel = fC->SymName(label);
            m_module->setEndLabel(endLabel);
            std::string_view moduleName = m_module->getName();
            moduleName = StringUtils::ltrim_until(moduleName, '@');
            moduleName = StringUtils::ltrim_until(moduleName, ':');
            moduleName = StringUtils::ltrim_until(moduleName, ':');
            if (endLabel != moduleName) {
              Location loc(fC->getFileId(m_module->getNodeIds()[0]),
                           fC->Line(m_module->getNodeIds()[0]),
                           fC->Column(m_module->getNodeIds()[0]),
                           m_compileDesign->getCompiler()
                               ->getSymbolTable()
                               ->registerSymbol(moduleName));
              Location loc2(fC->getFileId(id), fC->Line(id), fC->Column(id),
                            m_compileDesign->getCompiler()
                                ->getSymbolTable()
                                ->registerSymbol(endLabel));
              Error err(ErrorDefinition::COMP_UNMATCHED_LABEL, loc, loc2);
              m_compileDesign->getCompiler()->getErrorContainer()->addError(
                  err);
            }
          }
          break;
        }
        case VObjectType::paGenerate_region:
        case VObjectType::paLoop_generate_construct:
        case VObjectType::paGenerate_interface_loop_statement:
        case VObjectType::paGenerate_interface_conditional_statement:
        case VObjectType::paConditional_generate_construct: {
          if (collectType != CollectType::OTHER) break;
          FileCNodeId fnid(fC, id);
          m_module->addObject(type, fnid);
          if (m_instance) break;
          UHDM::VectorOfgen_stmt* stmts =
              m_helper.compileGenStmt(m_module, fC, m_compileDesign, id);
          if (m_module->getGenStmts() == nullptr) {
            m_module->setGenStmts(
                m_compileDesign->getSerializer().MakeGen_stmtVec());
          }
          for (auto st : *stmts) {
            m_module->getGenStmts()->push_back(st);
          }
          break;
        }
        default:
          break;
      }

      if (current.m_sibling) stack.push(current.m_sibling);
      if (current.m_child && (!skipChildren)) {
        if (!stopPoints.empty()) {
          bool stop = false;
          for (auto t : stopPoints) {
            if (t == current.m_type) {
              stop = true;
              break;
            }
          }
          if (!stop)
            if (current.m_child) stack.push(current.m_child);
        } else {
          if (current.m_child) stack.push(current.m_child);
        }
      }
    }
  }

  if (collectType == CollectType::DEFINITION) {
    for (Signal* port : m_module->getPorts()) {
      bool found = false;
      for (Signal* sig : m_module->getSignals()) {
        if (sig->getName() == port->getName()) {
          found = true;
          break;
        }
      }
      if (found == false) {
        m_module->getSignals().push_back(port);
      }
    }
  }
  return true;
}

bool CompileModule::checkModule_() {
  FileSystem* const fileSystem = FileSystem::getInstance();
  int32_t countMissingType = 0;
  int32_t countMissingDirection = 0;
  Location* missingTypeLoc = nullptr;
  Location* missingDirectionLoc = nullptr;
  // A name listed twice in a non-ANSI port list (`module id(a, a);
  // inout a;`) is one port: only one of its occurrences receives the
  // direction declaration.
  std::set<std::string_view> directed;
  for (Signal* port : m_module->m_ports)
    if (port->getDirection() != VObjectType::slNoType)
      directed.insert(port->getName());
  for (Signal* port : m_module->m_ports) {
    if (port->isInterface()) continue;
    if (port->getDirection() == VObjectType::slNoType &&
        directed.count(port->getName()))
      continue;
    // An empty port (`module m(a, , b);`) names nothing to declare.
    if (port->getName().empty() ||
        port->getName() == SymbolTable::getBadSymbol())
      continue;
    const FileContent* fC = port->getFileContent();
    NodeId portId = port->getNodeId();
    if (fC->Type(portId) == VObjectType::paPort) {
      NodeId expName = fC->Child(portId);
      if (fC->Type(expName) == VObjectType::slStringConst) {
        // Port expression
        continue;
      }
    }
    if (port->getType() == VObjectType::paData_type_or_implicit) {
      if (port->getDirection() == VObjectType::paPortDir_Out ||
          port->getDirection() == VObjectType::paPortDir_Inout) {
        if (countMissingType == 0)
          missingTypeLoc = new Location(
              fileSystem->copy(
                  port->getFileContent()->getFileId(port->getNodeId()),
                  m_symbols),
              port->getFileContent()->Line(port->getNodeId()),
              port->getFileContent()->Column(port->getNodeId()),
              m_symbols->registerSymbol(port->getName()));
        countMissingType++;
      }
    }
    if (port->getDirection() == VObjectType::slNoType) {
      if (countMissingDirection == 0)
        missingDirectionLoc = new Location(
            fileSystem->copy(
                port->getFileContent()->getFileId(port->getNodeId()),
                m_symbols),
            port->getFileContent()->Line(port->getNodeId()),
            port->getFileContent()->Column(port->getNodeId()),
            m_symbols->registerSymbol(port->getName()));
      countMissingDirection++;
    }
  }
  if (countMissingType) {
    Location countLoc(
        m_symbols->registerSymbol(std::to_string(countMissingType - 1)));
    if (countMissingType - 1 > 0) {
      Error err(ErrorDefinition::COMP_PORT_MISSING_TYPE, *missingTypeLoc,
                countLoc);
      m_errors->addError(err);
    } else {
      Error err(ErrorDefinition::COMP_PORT_MISSING_TYPE, *missingTypeLoc);
      m_errors->addError(err);
    }
    delete missingTypeLoc;
  }
  if (countMissingDirection) {
    Location countLoc(
        m_symbols->registerSymbol(std::to_string(countMissingDirection - 1)));
    if (countMissingDirection - 1 > 0) {
      Error err(ErrorDefinition::COMP_PORT_MISSING_DIRECTION,
                *missingDirectionLoc, countLoc);
      m_errors->addError(err);
    } else {
      Error err(ErrorDefinition::COMP_PORT_MISSING_DIRECTION,
                *missingDirectionLoc);
      m_errors->addError(err);
    }
    if (countMissingType) {
      Error err(ErrorDefinition::COMP_UNSPECIFIED_PORT, *missingDirectionLoc);
      m_errors->addError(err);
    }
    delete missingDirectionLoc;
  }

  return true;
}

bool CompileModule::checkInterface_() {
  FileSystem* const fileSystem = FileSystem::getInstance();
  int32_t countMissingType = 0;
  Location* missingTypeLoc = nullptr;
  for (auto& port : m_module->m_ports) {
    if (port->getType() == VObjectType::paData_type_or_implicit) {
      if (port->getDirection() == VObjectType::paPortDir_Out ||
          port->getDirection() == VObjectType::paPortDir_Inout) {
        if (countMissingType == 0)
          missingTypeLoc = new Location(
              fileSystem->copy(
                  port->getFileContent()->getFileId(port->getNodeId()),
                  m_symbols),
              port->getFileContent()->Line(port->getNodeId()), 0,
              m_symbols->registerSymbol(port->getName()));
        countMissingType++;
      }
    }
  }
  if (countMissingType) {
    Location countLoc(
        m_symbols->registerSymbol(std::to_string(countMissingType - 1)));
    if (countMissingType - 1 > 0) {
      Error err(ErrorDefinition::COMP_PORT_MISSING_TYPE, *missingTypeLoc,
                countLoc);
      m_errors->addError(err);
    } else {
      Error err(ErrorDefinition::COMP_PORT_MISSING_TYPE, *missingTypeLoc);
      m_errors->addError(err);
    }
    delete missingTypeLoc;
  }
  return true;
}

void CompileModule::compileClockingBlock_(const FileContent* fC, NodeId id) {
  /*
    n<cb> u<12> t<StringConst> p<21> s<20> l<39>
    n<> u<13> t<Edge_Posedge> p<19> s<18> l<39>
    n<clk> u<14> t<StringConst> p<17> s<16> l<39>
    n<> u<15> t<Bit_select> p<16> l<39>
    n<> u<16> t<Select> p<17> c<15> l<39>
    n<> u<17> t<Primary> p<18> c<14> l<39>
    n<> u<18> t<Expression> p<19> c<17> l<39>
    n<> u<19> t<Event_expression> p<20> c<13> l<39>
    n<> u<20> t<Clocking_event> p<21> c<19> l<39>
    n<> u<21> t<Clocking_declaration> p<22> c<12> l<39>
   */

  NodeId clocking_block_type = fC->Child(id);
  NodeId clocking_block_name;
  SymbolId clocking_block_symbol;
  ClockingBlock::Type type = ClockingBlock::Regular;
  if (fC->Type(clocking_block_type) == VObjectType::paDEFAULT)
    type = ClockingBlock::Default;
  else if (fC->Type(clocking_block_type) == VObjectType::paGLOBAL)
    type = ClockingBlock::Global;
  else if (fC->Type(clocking_block_type) == VObjectType::slStringConst)
    clocking_block_name = clocking_block_type;
  NodeId clocking_event = fC->Sibling(clocking_block_type);
  if (fC->Type(clocking_event) == VObjectType::slStringConst) {
    clocking_block_name = clocking_event;
    clocking_event = fC->Sibling(clocking_block_name);
  }
  if (clocking_block_name)
    clocking_block_symbol =
        m_symbols->registerSymbol(fC->SymName(clocking_block_name));
  else
    clocking_block_symbol = m_symbols->registerSymbol("unnamed_clocking_block");
  UHDM::clocking_block* cblock = m_helper.compileClockingBlock(
      m_module, fC, id, m_compileDesign, nullptr, m_instance);
  ClockingBlock cb(fC, clocking_block_type, clocking_event, type, cblock);
  m_module->addClockingBlock(clocking_block_symbol, cb);
}

}  // namespace SURELOG
