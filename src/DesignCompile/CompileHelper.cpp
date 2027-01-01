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
 * File:   CompileHelper.cpp
 * Author: alain
 *
 * Created on May 14, 2019, 8:03 PM
 */

#include "Surelog/DesignCompile/CompileHelper.h"

#include "Surelog/CommandLine/CommandLineParser.h"
#include "Surelog/Common/FileSystem.h"
#include "Surelog/Common/NodeId.h"
#include "Surelog/Common/PathId.h"
#include "Surelog/Design/DataType.h"
#include "Surelog/Design/DesignComponent.h"
#include "Surelog/Design/DummyType.h"
#include "Surelog/Design/Enum.h"
#include "Surelog/Design/FileCNodeId.h"
#include "Surelog/Design/FileContent.h"
#include "Surelog/Design/Function.h"
#include "Surelog/Design/LetStmt.h"
#include "Surelog/Design/ModuleDefinition.h"
#include "Surelog/Design/ModuleInstance.h"
#include "Surelog/Design/Netlist.h"
#include "Surelog/Design/ParamAssign.h"
#include "Surelog/Design/Parameter.h"
#include "Surelog/Design/Signal.h"
#include "Surelog/Design/SimpleType.h"
#include "Surelog/Design/Statement.h"
#include "Surelog/Design/Struct.h"
#include "Surelog/Design/TfPortItem.h"
#include "Surelog/Design/Union.h"
#include "Surelog/Design/VObject.h"
#include "Surelog/Design/ValuedComponentI.h"
#include "Surelog/DesignCompile/CompileDesign.h"
#include "Surelog/DesignCompile/UhdmWriter.h"
#include "Surelog/ErrorReporting/Error.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/ErrorReporting/Location.h"
#include "Surelog/Library/Library.h"
#include "Surelog/Package/Package.h"
#include "Surelog/SourceCompile/Compiler.h"
#include "Surelog/SourceCompile/SymbolTable.h"
#include "Surelog/SourceCompile/VObjectTypes.h"
#include "Surelog/Testbench/ClassDefinition.h"
#include "Surelog/Testbench/Program.h"
#include "Surelog/Testbench/TypeDef.h"
#include "Surelog/Testbench/Variable.h"
#include "Surelog/Utils/NumUtils.h"
#include "Surelog/Utils/StringUtils.h"

// UHDM
#include <uhdm/BaseClass.h>
#include <uhdm/ElaboratorListener.h>
#include <uhdm/ExprEval.h>
#include <uhdm/clone_tree.h>
#include <uhdm/expr.h>
#include <uhdm/sv_vpi_user.h>
#include <uhdm/uhdm.h>
#include <uhdm/uhdm_types.h>
#include <uhdm/vpi_user.h>

#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace SURELOG {

using namespace UHDM;  // NOLINT (we use a good chunk of these here)

void CompileHelper::checkForLoops(bool on) {
  m_checkForLoops = on;
  m_stackLevel = 0;
  m_unwind = false;
}

bool CompileHelper::loopDetected(PathId fileId, uint32_t lineNumber,
                                 CompileDesign* compileDesign,
                                 ValuedComponentI* instance) {
#if defined(_WIN32) || defined(__MINGW32__) || defined(__CYGWIN__)
  constexpr int32_t kMaxAllowedStackDepth = 100;
#else
  constexpr int32_t kMaxAllowedStackDepth = 1000;
#endif
  if (m_checkForLoops) {
    if ((m_stackLevel > kMaxAllowedStackDepth) || (m_unwind)) {
      std::string instName;
      if (ModuleInstance* inst =
              valuedcomponenti_cast<ModuleInstance*>(instance)) {
        instName = inst->getFullPathName();
      }
      Location loc(fileId, lineNumber, 0, m_symbols->registerSymbol(instName));
      Error err(ErrorDefinition::ELAB_EXPRESSION_LOOP, loc);
      m_errors->addError(err);
      m_unwind = true;
      return true;
    }
  }
  return false;
}

bool CompileHelper::importPackage(DesignComponent* scope, Design* design,
                                  const FileContent* fC, NodeId id,
                                  CompileDesign* compileDesign,
                                  bool inPackage) {
  Serializer& s = compileDesign->getSerializer();
  FileCNodeId fnid(fC, id);
  scope->addObject(VObjectType::paPackage_import_item, fnid);

  NodeId nameId = fC->Child(id);
  const std::string_view pack_name = fC->SymName(nameId);
  std::string object_name;
  if (NodeId objId = fC->Sibling(nameId)) {
    if (fC->Type(objId) == VObjectType::slStringConst) {
      object_name = fC->SymName(objId);
    }
  }
  Package* def = design->getPackage(pack_name);
  if (def) {
    if (def == scope)  // skip
      return true;
    scope->addAccessPackage(def);
    auto& classSet = def->getObjects(VObjectType::paClass_declaration);
    for (const auto& cls : classSet) {
      const FileContent* packageFile = cls.fC;
      NodeId classDef = packageFile->Sibling(cls.nodeId);
      const std::string_view name = packageFile->SymName(classDef);
      if (!object_name.empty()) {
        if (name != object_name) continue;
      }
      std::string fullName = StrCat(def->getName(), "::", name);
      DesignComponent* comp = packageFile->getComponentDefinition(fullName);
      FileCNodeId fnid(packageFile, classDef);
      scope->addNamedObject(name, fnid, comp);
      scope->insertDataType(name, (ClassDefinition*)comp);
    }
    // Interface classes (LRM 8.26) are not in that object set.
    for (const auto& [name, cdef] : def->getClassDefinitions()) {
      if (cdef == nullptr) continue;
      const FileContent* cfC = cdef->getFileContent();
      if (cfC == nullptr || cfC->Type(cdef->getNodeId()) !=
                                VObjectType::paInterface_class_declaration)
        continue;
      if (!object_name.empty() && name != object_name) continue;
      scope->addNamedObject(
          name, FileCNodeId(cdef->getFileContent(), cdef->getNodeId()), cdef);
      scope->insertDataType(name, cdef);
    }
    // Typespecs
    auto& typeSet = def->getDataTypeMap();
    for (auto& type : typeSet) {
      if (!object_name.empty()) {
        if (type.first != object_name) continue;
      }
      scope->insertDataType(type.first, type.second);
    }
    // Variables
    auto& variableSet = def->getVariables();
    for (auto& var : variableSet) {
      if (!object_name.empty()) {
        if (var.first != object_name) continue;
      }
      scope->addVariable(var.second);
      Value* val = def->getValue(var.first);
      if (val) {
        scope->setValue(var.first, m_exprBuilder.clone(val), m_exprBuilder);
      }
    }
    // Nets
    auto& netSet = def->getSignals();
    for (auto& net : netSet) {
      if (!object_name.empty()) {
        if (net->getName() != object_name) continue;
      }
      scope->getSignals().push_back(net);
      scope->addImportedSignal(net);
    }
    // Incomplete bindings
    for (auto& var : def->getLateBinding()) {
      scope->needLateBinding(var);
    }
    for (auto& var : def->getLateTypedefBinding()) {
      scope->needLateTypedefBinding(var);
    }

    // LRM 26.3: an explicit `import pkg::name;` shadows a wildcard import of
    // the same name whichever comes first -- `import reg_pkg::*; import
    // macro_pkg::OtpWidth;` must read macro_pkg's OtpWidth (opentitan
    // otp_ctrl_dai: both packages declare it, 16 vs 2, and the module's
    // `32 / OtpWidth - 1` folded against reg_pkg's).
    const bool explicit_import = !object_name.empty();
    // Type parameters
    auto& paramSet = def->getParameterMap();
    for (auto& param : paramSet) {
      if (explicit_import) {
        if (param.first != object_name) continue;
      } else if (scope->isExplicitImport(param.first)) {
        continue;
      }
      // A parameter the scope declares ITSELF is not shadowed by the import
      // (LRM 26.3); the reverse order (import first) is resolved in
      // DesignComponent::insertParameter.
      if (Parameter* local = scope->getParameter(param.first);
          local && local->importedPackage().empty())
        continue;
      if (explicit_import) scope->dropImportedParameter(param.first);
      Parameter* orig = param.second;
      Parameter* clone = new Parameter(*orig);
      clone->setImportedPackage(pack_name);
      scope->insertParameter(clone);
      UHDM::any* p = orig->getUhdmParam();

      UHDM::VectorOfany* parameters = scope->getParameters();
      if (parameters == nullptr) {
        scope->setParameters(s.MakeAnyVec());
        parameters = scope->getParameters();
      }

      if (p) {
        ElaboratorContext elaboratorContext(&s, false, true);
        any* pclone = UHDM::clone_tree(p, &elaboratorContext);
        if (pclone->UhdmType() == uhdmtype_parameter) {
          type_parameter* the_p = (type_parameter*)pclone;
          the_p->VpiImported(pack_name);
          if (const ref_typespec* rt = the_p->Typespec()) {
            if (rt->Actual_typespec<unsupported_typespec>() != nullptr) {
              scope->needLateTypedefBinding(the_p);
            }
          }
        } else {
          parameter* the_p = (parameter*)pclone;
          the_p->VpiImported(pack_name);
          if (const ref_typespec* rt = the_p->Typespec()) {
            if (rt->Actual_typespec<unsupported_typespec>() != nullptr) {
              scope->needLateTypedefBinding(the_p);
            }
          }
        }
        parameters->push_back(pclone);
        clone->setUhdmParam(pclone);
      }
    }

    // Regular parameter
    auto& params = def->getParamAssignVec();
    for (ParamAssign* orig : params) {
      if (const UHDM::param_assign* pass = orig->getUhdmParamAssign();
          pass && pass->Lhs()) {
        const std::string_view pname = pass->Lhs()->VpiName();
        if (explicit_import) {
          if (pname != object_name) continue;
        } else if (scope->isExplicitImport(pname)) {
          continue;
        }
        if (Parameter* local = scope->getParameter(pname);
            local && local->importedPackage().empty())
          continue;
        if (explicit_import) {
          scope->dropImportedParamAssign(pname);
          scope->addExplicitImport(pname);
        }
      } else if (explicit_import) {
        continue;
      }
      ParamAssign* clone = new ParamAssign(*orig);
      scope->addParamAssign(clone);
      UHDM::param_assign* pass = clone->getUhdmParamAssign();

      UHDM::VectorOfparam_assign* param_assigns = scope->getParam_assigns();
      if (param_assigns == nullptr) {
        scope->setParam_assigns(s.MakeParam_assignVec());
        param_assigns = scope->getParam_assigns();
      }
      UHDM::VectorOfany* parameters = scope->getParameters();
      if (parameters == nullptr) {
        scope->setParameters(s.MakeAnyVec());
        parameters = scope->getParameters();  // NOLINT(*.DeadStores)
      }

      ElaboratorContext elaboratorContext(&s, false, true);
      UHDM::param_assign* cpass =
          (UHDM::param_assign*)UHDM::clone_tree(pass, &elaboratorContext);
      clone->setUhdmParamAssign(cpass);
      param_assigns->push_back(cpass);
      UHDM::any* orig_p = (UHDM::any*)cpass->Lhs();
      UHDM::any* pclone =
          orig_p;  // The param_assign clone already cloned the param
      cpass->Lhs(pclone);
      if (pclone->UhdmType() == uhdmparameter) {
        parameter* the_p = (parameter*)pclone;
        the_p->VpiImported(pack_name);
        if (const ref_typespec* rt = the_p->Typespec()) {
          if (rt->Actual_typespec<unsupported_typespec>() != nullptr) {
            scope->needLateTypedefBinding(the_p);
          }
        }
      }
    }

    // Values (from enum declarations...)
    auto& values = def->getMappedValues();
    for (auto& mvalue : values) {
      if (explicit_import) {
        if (mvalue.first != object_name) continue;
      } else if (scope->isExplicitImport(mvalue.first)) {
        continue;
      }
      if (mvalue.second.first->isValid())
        scope->setValue(mvalue.first, m_exprBuilder.clone(mvalue.second.first),
                        m_exprBuilder, mvalue.second.second);
    }
    for (auto& cvalue : def->getComplexValues()) {
      if (explicit_import) {
        if (cvalue.first != object_name) continue;
      } else if (scope->isExplicitImport(cvalue.first)) {
        continue;
      }
      scope->setComplexValue(cvalue.first, cvalue.second);
    }

    // tasks/functions
    VectorOftask_func* funcs = def->getTask_funcs();
    if (funcs) {
      VectorOftask_func* sfuncs = scope->getTask_funcs();
      if (sfuncs == nullptr) {
        sfuncs = s.MakeTask_funcVec();
      }
      for (auto& func : *funcs) {
        if (!object_name.empty()) {
          if (func->VpiName() != object_name) continue;
        }
        bool duplicate = false;
        for (auto& f : *sfuncs) {
          if (f->VpiName() == func->VpiName()) {
            duplicate = true;
            break;
          }
        }
        if (!duplicate) {
          if (inPackage) {
            ElaboratorContext elaboratorContext(&s, false,
                                                /*mute errors */ true);
            task_func* clone =
                (task_func*)UHDM::clone_tree((any*)func, &elaboratorContext);
            sfuncs->push_back(clone);
          } else {
            sfuncs->push_back(func);
          }
        }
      }
      scope->setTask_funcs(sfuncs);
    }
  } else {
    Location loc(fC->getFileId(id), fC->Line(id), fC->Column(id),
                 m_symbols->registerSymbol(pack_name));
    Error err(ErrorDefinition::COMP_UNDEFINED_PACKAGE, loc);
    m_errors->addError(err);
  }

  return true;
}

UHDM::constant* CompileHelper::constantFromValue(Value* val,
                                                 CompileDesign* compileDesign) {
  Serializer& s = compileDesign->getSerializer();
  Value::Type valueType = val->getType();
  UHDM::constant* c = nullptr;
  switch (valueType) {
    case Value::Type::Scalar: {
      c = s.MakeConstant();
      c->VpiConstType(vpiScalarVal);
      c->VpiValue(val->uhdmValue());
      c->VpiDecompile(val->decompiledValue());
      c->VpiSize(1);
      break;
    }
    case Value::Type::Binary: {
      c = s.MakeConstant();
      c->VpiConstType(vpiBinStrVal);
      c->VpiValue(val->uhdmValue());
      c->VpiDecompile(val->decompiledValue());
      c->VpiSize(val->getSize());
      break;
    }
    case Value::Type::Hexadecimal: {
      c = s.MakeConstant();
      c->VpiConstType(vpiHexStrVal);
      c->VpiValue(val->uhdmValue());
      c->VpiDecompile(val->decompiledValue());
      c->VpiSize(val->getSize());
      break;
    }
    case Value::Type::Octal: {
      c = s.MakeConstant();
      c->VpiConstType(vpiOctStrVal);
      c->VpiValue(val->uhdmValue());
      c->VpiDecompile(val->decompiledValue());
      c->VpiSize(val->getSize());
      break;
    }
    case Value::Type::Unsigned:
    case Value::Type::Integer: {
      c = s.MakeConstant();
      c->VpiConstType(vpiIntVal);
      c->VpiValue(val->uhdmValue());
      c->VpiDecompile(val->decompiledValue());
      c->VpiSize(val->getSize());
      break;
    }
    case Value::Type::Double: {
      c = s.MakeConstant();
      c->VpiConstType(vpiRealVal);
      c->VpiValue(val->uhdmValue());
      c->VpiDecompile(val->decompiledValue());
      c->VpiSize(val->getSize());
      break;
    }
    case Value::Type::String: {
      c = s.MakeConstant();
      c->VpiConstType(vpiStringVal);
      c->VpiValue(val->uhdmValue());
      c->VpiDecompile(val->decompiledValue());
      c->VpiSize(val->getSize());
      break;
    }
    case Value::Type::None:
    default: {
      // return nullptr
    }
  }
  return c;
}

bool CompileHelper::compileTfPortList(Procedure* parent, const FileContent* fC,
                                      NodeId tf_port_list,
                                      TfPortList& targetList) {
  bool result = true;
  /*
   n<c1> u<7> t<StringConst> p<29> s<27> l<10>
   n<> u<8> t<IntegerAtomType_Int> p<9> l<12>
   n<> u<9> t<Data_type> p<10> c<8> l<12>
   n<> u<10> t<Function_data_type> p<11> c<9> l<12>
   n<> u<11> t<Function_data_type_or_implicit> p<24> c<10> s<12> l<12>
   n<try_get> u<12> t<StringConst> p<24> s<22> l<12>
   n<> u<13> t<IntegerAtomType_Int> p<14> l<12>
   n<> u<14> t<Data_type> p<15> c<13> l<12>
   n<> u<15> t<Data_type_or_implicit> p<21> c<14> s<16> l<12>
   n<keyCount> u<16> t<StringConst> p<21> s<20> l<12>
   n<1> u<17> t<IntConst> p<18> l<12>
   n<> u<18> t<Primary_literal> p<19> c<17> l<12>
   n<> u<19> t<Primary> p<20> c<18> l<12>
   n<> u<20> t<Expression> p<21> c<19> l<12>
   n<> u<21> t<Tf_port_item> p<22> c<15> l<12>
   n<> u<22> t<Tf_port_list> p<24> c<21> s<23> l<12>
   n<> u<23> t<Endfunction> p<24> l<13>
   n<> u<24> t<Function_body_declaration> p<25> c<11> l<12>
   n<> u<25> t<Function_declaration> p<26> c<24> l<12>
   n<> u<26> t<Class_method> p<27> c<25> l<12>
  */
  /*
   Or
   n<get> u<47> t<StringConst> p<55> s<53> l<18>
   n<> u<48> t<PortDir_Ref> p<49> l<18>
   n<> u<49> t<Tf_port_direction> p<52> c<48> s<50> l<18>
   n<> u<50> t<Data_type_or_implicit> p<52> s<51> l<18>
   n<message> u<51> t<StringConst> p<52> l<18>
   n<> u<52> t<Tf_port_item> p<53> c<49> l<18>
  */
  // Compile arguments
  if (tf_port_list && (fC->Type(tf_port_list) == VObjectType::paTf_port_list)) {
    NodeId tf_port_item = fC->Child(tf_port_list);
    while (tf_port_item) {
      Value* value = nullptr;
      NodeId tf_data_type_or_implicit = fC->Child(tf_port_item);
      NodeId tf_data_type = fC->Child(tf_data_type_or_implicit);
      VObjectType tf_port_direction_type = fC->Type(tf_data_type_or_implicit);
      NodeId tf_param_name = fC->Sibling(tf_data_type_or_implicit);
      if (tf_port_direction_type == VObjectType::paTfPortDir_Ref ||
          tf_port_direction_type == VObjectType::paTfPortDir_ConstRef ||
          tf_port_direction_type == VObjectType::paTfPortDir_Inp ||
          tf_port_direction_type == VObjectType::paTfPortDir_Out ||
          tf_port_direction_type == VObjectType::paTfPortDir_Inout) {
        tf_data_type = fC->Sibling(tf_data_type_or_implicit);
        tf_param_name = fC->Sibling(tf_data_type);
      } else {
        tf_port_direction_type = VObjectType::sl_INVALID_;
      }
      NodeId type = fC->Child(tf_data_type);
      VObjectType the_type = fC->Type(type);
      std::string typeName;
      if (the_type == VObjectType::slStringConst) {
        typeName = fC->SymName(type);
      } else if (the_type == VObjectType::paClass_scope) {
        NodeId class_type = fC->Child(type);
        NodeId class_name = fC->Child(class_type);
        NodeId symb_id = fC->Sibling(type);
        typeName.assign(fC->SymName(class_name))
            .append("::")
            .append(fC->SymName(symb_id));
      } else {
        typeName = VObject::getTypeName(the_type);
      }
      const std::string_view name = fC->SymName(tf_param_name);
      NodeId expression = fC->Sibling(tf_param_name);
      DataType* dtype = new DataType(fC, type, typeName, fC->Type(type));

      if (expression &&
          (fC->Type(expression) != VObjectType::paVariable_dimension) &&
          (dtype->getType() != VObjectType::slStringConst)) {
        value = m_exprBuilder.evalExpr(fC, expression, parent->getParent());
      }
      NodeId range;
      TfPortItem* param = new TfPortItem(parent, fC, tf_port_item, range, name,
                                         dtype, value, tf_port_direction_type);
      targetList.push_back(param);
      tf_port_item = fC->Sibling(tf_port_item);
    }
  }
  return result;
}

// Parse a Verilog Integral_number token used as an enum-member range bound
// ("12'h003", "5'd31", "31", "8'b1010") into its integer value.  Used to expand
// ranged enum members `name[hi:lo] = base` into the indexed constants
// name<lo>..name<hi> (LRM 6.19.1) -- by compileTypeDef here and by the
// anonymous-enum path in CompileType.cpp.
int64_t CompileHelper::parseEnumRangeBound(std::string_view tok) {
  std::string s(tok);
  s.erase(std::remove(s.begin(), s.end(), '_'), s.end());
  int base = 10;
  std::string digits = s;
  const size_t q = s.find('\'');
  if (q != std::string::npos) {
    size_t bi = q + 1;
    if (bi < s.size() && (s[bi] == 's' || s[bi] == 'S')) bi++;
    if (bi < s.size()) {
      const char b = (s[bi] >= 'A' && s[bi] <= 'Z') ? (s[bi] + 32) : s[bi];
      if (b == 'h')
        base = 16;
      else if (b == 'o')
        base = 8;
      else if (b == 'b')
        base = 2;
      else
        base = 10;  // 'd'
      bi++;
    }
    digits = s.substr(bi);
  }
  int64_t v = 0;
  if (!digits.empty()) {
    try {
      v = std::stoll(digits, nullptr, base);
    } catch (...) {
      v = 0;
    }
  }
  return v;
}

const DataType* CompileHelper::compileTypeDef(DesignComponent* scope,
                                              const FileContent* fC,
                                              NodeId data_declaration,
                                              CompileDesign* compileDesign,
                                              Reduce reduce, UHDM::any* pstmt) {
  DataType* newType = nullptr;
  Serializer& s = compileDesign->getSerializer();
  UHDM::VectorOftypespec* typespecs = nullptr;
  if (pstmt) {
    UHDM::scope* scope = any_cast<UHDM::scope*>(pstmt);
    if (scope) {
      typespecs = scope->Typespecs();
      if (typespecs == nullptr) {
        typespecs = s.MakeTypespecVec();
        scope->Typespecs(typespecs);
      }
    }
  }
  /*
   n<> u<1> t<IntVec_TypeBit> p<12> s<11> l<5>
   n<1> u<2> t<IntConst> p<3> l<5>
   n<> u<3> t<Primary_literal> p<4> c<2> l<5>
   n<> u<4> t<Constant_primary> p<5> c<3> l<5>
   n<> u<5> t<Constant_expression> p<10> c<4> s<9> l<5>
   n<0> u<6> t<IntConst> p<7> l<5>
   n<> u<7> t<Primary_literal> p<8> c<6> l<5>
   n<> u<8> t<Constant_primary> p<9> c<7> l<5>
   n<> u<9> t<Constant_expression> p<10> c<8> l<5>
   n<> u<10> t<Constant_range> p<11> c<5> l<5>
   n<> u<11> t<Packed_dimension> p<12> c<10> l<5>
   n<> u<12> t<Enum_base_type> p<21> c<1> s<14> l<5>
   n<UVM_INFO> u<13> t<StringConst> p<14> l<7>
   n<> u<14> t<Enum_name_declaration> p<21> c<13> s<16> l<7>
   n<UVM_WARNING> u<15> t<StringConst> p<16> l<8>
   n<> u<16> t<Enum_name_declaration> p<21> c<15> s<18> l<8>
   n<UVM_ERROR> u<17> t<StringConst> p<18> l<9>
   n<> u<18> t<Enum_name_declaration> p<21> c<17> s<20> l<9>
   n<UVM_FATAL> u<19> t<StringConst> p<20> l<10>
   n<> u<20> t<Enum_name_declaration> p<21> c<19> l<10>
   n<> u<21> t<Data_type> p<23> c<12> s<22> l<5>
   n<uvm_severity> u<22> t<StringConst> p<23> l<11>
   n<> u<23> t<Type_declaration> p<24> c<21> l<5>
   n<> u<24> t<Data_declaration> p<25> c<23> l<5>
   */

  NodeId type_declaration = fC->Child(data_declaration);
  NodeId data_type = fC->Child(type_declaration);

  VObjectType dtype = fC->Type(data_type);
  NodeId type_name;
  if (dtype == VObjectType::paClass_keyword ||
      dtype == VObjectType::paStruct_keyword ||
      dtype == VObjectType::paUnion_keyword ||
      dtype == VObjectType::paInterface_class_keyword ||
      dtype == VObjectType::paEnum_keyword) {
    type_name = fC->Sibling(data_type);
    const std::string_view name = fC->SymName(type_name);
    const TypeDef* prevDef = scope->getTypeDef(name);
    if (prevDef) return prevDef;
    if (fC->Type(type_name) == VObjectType::slStringConst) {
      TypeDef* newTypeDef = new TypeDef(fC, type_declaration, type_name, name);
      scope->insertTypeDef(newTypeDef);
      newType = newTypeDef;
      return newType;
    }
  } else if (dtype == VObjectType::slStringConst) {
    NodeId btype = data_type;
    NodeId Select = fC->Sibling(btype);
    if (fC->Type(Select) == VObjectType::paConstant_bit_select) {
      NodeId subType = fC->Sibling(Select);
      NodeId nameId = fC->Sibling(subType);
      if (nameId) {
        data_type = subType;
      } else {
        return nullptr;
      }
      type_name = fC->Sibling(data_type);
      data_type = btype;
    }
  } else {
    if (dtype != VObjectType::paData_type) {
      return nullptr;
    }
    type_name = fC->Sibling(data_type);
  }

  const NodeId Variable_dimension = fC->Sibling(type_name);
  array_typespec* array_tps = nullptr;
  packed_array_typespec* packed_array_tps = nullptr;
  function* resolution_func = nullptr;
  std::string resolutionFunctionName;
  if (Variable_dimension) {
    if (fC->Type(Variable_dimension) == VObjectType::slStringConst) {
      std::string_view name = fC->SymName(Variable_dimension);
      std::pair<task_func*, DesignComponent*> ret =
          getTaskFunc(name, scope, compileDesign, nullptr, nullptr);
      task_func* tf = ret.first;
      resolution_func = any_cast<function*>(tf);
      resolutionFunctionName = name;
    } else {
      array_tps = s.MakeArray_typespec();
      fC->populateCoreMembers(
          data_type, Variable_dimension ? Variable_dimension : data_type,
          array_tps);
      int32_t size;
      if (VectorOfrange* ranges =
              compileRanges(scope, fC, Variable_dimension, compileDesign,
                            reduce, array_tps, nullptr, size, false)) {
        array_tps->Ranges(ranges);
      }
    }
  }
  std::string_view name = fC->SymName(type_name);
  std::string fullName(name);
  if (Package* pack = valuedcomponenti_cast<Package*>(scope)) {
    fullName.assign(pack->getName()).append("::").append(name);
  }
  if (scope) {
    const TypeDef* prevDef = scope->getTypeDef(name);
    if (prevDef && !prevDef->isForwardDeclaration()) {
      Location loc1(fC->getFileId(data_type), fC->Line(data_type),
                    fC->Column(data_type), m_symbols->registerSymbol(name));
      const FileContent* prevFile = prevDef->getFileContent();
      NodeId prevNode = prevDef->getNodeId();
      Location loc2(prevFile->getFileId(prevNode), prevFile->Line(prevNode),
                    prevFile->Column(prevNode),
                    m_symbols->registerSymbol(name));
      Error err(ErrorDefinition::COMP_MULTIPLY_DEFINED_TYPEDEF, loc1, loc2);
      m_errors->addError(err);
    }
  }

  VObjectType base_type = fC->Type(data_type);

  DataType* type = new DataType(fC, data_type, name, base_type);
  // A local typedef shadows any same-named type brought in by a wildcard
  // `import pkg::*` earlier in the scope (LRM 26.3) — override, since the
  // import (processed at the module header) inserted first and emplace would
  // keep it (kmac_errchk's local 6-bit `st_e` vs the wildcard kmac_pkg::st_e at
  // 10-bit).
  if (scope) scope->insertDataType(name, type, /*overwrite=*/true);

  // Enum or Struct or Union
  NodeId enum_base_type = fC->Child(data_type);
  bool enumType = false;
  bool structType = false;
  NodeId Packed_dimension = fC->Sibling(enum_base_type);
  if (Packed_dimension &&
      (fC->Type(Packed_dimension) == VObjectType::paPacked_dimension)) {
    packed_array_tps = s.MakePacked_array_typespec();
    fC->populateCoreMembers(data_type, data_type, packed_array_tps);
    int32_t size;
    if (VectorOfrange* ranges =
            compileRanges(scope, fC, Packed_dimension, compileDesign, reduce,
                          packed_array_tps, nullptr, size, false)) {
      packed_array_tps->Ranges(ranges);
    }
  }
  NodeId enum_name_declaration;
  if (fC->Type(enum_base_type) == VObjectType::paEnum_base_type) {
    enum_name_declaration = fC->Sibling(enum_base_type);
    enumType = true;
  } else if (fC->Type(enum_base_type) == VObjectType::paEnum_name_declaration) {
    enumType = true;
    enum_name_declaration = enum_base_type;
    enum_base_type = InvalidNodeId;
  } else if (fC->Type(enum_base_type) == VObjectType::paStruct_union) {
    structType = true;
    NodeId struct_or_union = fC->Child(enum_base_type);
    VObjectType struct_or_union_type = fC->Type(struct_or_union);
    TypeDef* newTypeDef = new TypeDef(fC, type_declaration, type_name, name);

    if (struct_or_union_type == VObjectType::paStruct_keyword) {
      Struct* st = new Struct(fC, type_name, enum_base_type);
      newTypeDef->setDataType(st);
      newTypeDef->setDefinition(st);
      UHDM::typespec* ts =
          compileTypespec(scope, fC, enum_base_type, compileDesign, reduce,
                          nullptr, nullptr, false);
      fC->populateCoreMembers(data_type, data_type, ts);
      if ((reduce == Reduce::Yes) && (valuedcomponenti_cast<Package*>(scope))) {
        ts->Instance(scope->getUhdmInstance());
      }
      if (array_tps) {
        st->setTypespec(array_tps);
        if (array_tps->Elem_typespec() == nullptr) {
          ref_typespec* rt = s.MakeRef_typespec();
          rt->VpiParent(array_tps);
          array_tps->Elem_typespec(rt);
        }
        array_tps->Elem_typespec()->Actual_typespec(ts);
        array_tps->VpiName(fullName);
        if (typespecs) typespecs->push_back(array_tps);
      } else if (packed_array_tps) {
        st->setTypespec(packed_array_tps);
        if (packed_array_tps->Elem_typespec() == nullptr) {
          ref_typespec* rt = s.MakeRef_typespec();
          rt->VpiParent(packed_array_tps);
          packed_array_tps->Elem_typespec(rt);
        }
        packed_array_tps->Elem_typespec()->Actual_typespec(ts);
        packed_array_tps->VpiName(fullName);
        if (typespecs) typespecs->push_back(packed_array_tps);
      } else {
        ts->VpiName(fullName);
        st->setTypespec(ts);
        if (typespecs) typespecs->push_back(ts);
      }
    } else if (struct_or_union_type == VObjectType::paUnion_keyword) {
      Union* st = new Union(fC, type_name, enum_base_type);
      newTypeDef->setDataType(st);
      newTypeDef->setDefinition(st);
      UHDM::typespec* ts =
          compileTypespec(scope, fC, enum_base_type, compileDesign, reduce,
                          nullptr, nullptr, false);
      fC->populateCoreMembers(data_type, data_type, ts);
      if ((reduce == Reduce::Yes) && (valuedcomponenti_cast<Package*>(scope))) {
        ts->Instance(scope->getUhdmInstance());
      }
      if (array_tps) {
        st->setTypespec(array_tps);
        if (array_tps->Elem_typespec() == nullptr) {
          ref_typespec* rt = s.MakeRef_typespec();
          rt->VpiParent(array_tps);
          array_tps->Elem_typespec(rt);
        }
        array_tps->Elem_typespec()->Actual_typespec(ts);
        array_tps->VpiName(fullName);
        if (typespecs) typespecs->push_back(array_tps);
      } else if (packed_array_tps) {
        st->setTypespec(packed_array_tps);
        if (packed_array_tps->Elem_typespec() == nullptr) {
          ref_typespec* rt = s.MakeRef_typespec();
          rt->VpiParent(packed_array_tps);
          packed_array_tps->Elem_typespec(rt);
        }
        packed_array_tps->Elem_typespec()->Actual_typespec(ts);
        packed_array_tps->VpiName(fullName);
        if (typespecs) typespecs->push_back(packed_array_tps);
      } else {
        ts->VpiName(fullName);
        st->setTypespec(ts);
        if (typespecs) typespecs->push_back(ts);
      }
    }

    if (scope) {
      DesignComponent::DataTypeMap dmap = scope->getDataTypeMap();
      DesignComponent::DataTypeMap::iterator itr = dmap.find(name);
      if (itr != dmap.end()) {
        dmap.erase(itr);
      }
    }

    type->setDefinition(newTypeDef);
    if (scope) scope->insertTypeDef(newTypeDef);
    newType = newTypeDef;
  }
  if (enumType) {
    TypeDef* newTypeDef =
        new TypeDef(fC, type_declaration, enum_base_type, name);
    int32_t val = 0;
    Enum* the_enum = new Enum(fC, type_name, enum_base_type);
    newTypeDef->setDataType(the_enum);
    newTypeDef->setDefinition(the_enum);
    the_enum->setBaseTypespec(
        compileTypespec(scope, fC, fC->Child(enum_base_type), compileDesign,
                        reduce, nullptr, nullptr, false));

    UHDM::enum_typespec* enum_t = s.MakeEnum_typespec();

    if (array_tps) {
      the_enum->setTypespec(array_tps);
      if (array_tps->Elem_typespec() == nullptr) {
        ref_typespec* rt = s.MakeRef_typespec();
        rt->VpiParent(array_tps);
        array_tps->Elem_typespec(rt);
      }
      array_tps->Elem_typespec()->Actual_typespec(enum_t);
      array_tps->VpiName(name);
      if (typespecs) typespecs->push_back(array_tps);
    } else if (packed_array_tps) {
      the_enum->setTypespec(packed_array_tps);
      if (packed_array_tps->Elem_typespec() == nullptr) {
        ref_typespec* rt = s.MakeRef_typespec();
        rt->VpiParent(packed_array_tps);
        packed_array_tps->Elem_typespec(rt);
      }
      packed_array_tps->Elem_typespec()->Actual_typespec(enum_t);
      packed_array_tps->VpiName(name);
      if (typespecs) typespecs->push_back(packed_array_tps);
    } else {
      enum_t->VpiName(fullName);
      the_enum->setTypespec(enum_t);
      if (typespecs) typespecs->push_back(enum_t);
    }

    the_enum->getFileContent()->populateCoreMembers(type_declaration,
                                                    type_declaration, enum_t);

    // Enum basetype
    if (UHDM::typespec* basets = the_enum->getBaseTypespec()) {
      if (enum_t->Base_typespec() == nullptr) {
        ref_typespec* rt = s.MakeRef_typespec();
        rt->VpiParent(enum_t);
        enum_t->Base_typespec(rt);
      }
      enum_t->Base_typespec()->Actual_typespec(basets);
    }
    if ((reduce == Reduce::Yes) && (valuedcomponenti_cast<Package*>(scope))) {
      enum_t->Instance(scope->getUhdmInstance());
    }
    // Enum values
    VectorOfenum_const* econsts = s.MakeEnum_constVec();
    enum_t->Enum_consts(econsts);
    uint64_t baseSize = 64;
    if (const ref_typespec* rt = enum_t->Base_typespec()) {
      if (const typespec* ts = rt->Actual_typespec()) {
        bool invalidValue = false;
        baseSize = Bits(ts, invalidValue, scope, compileDesign, reduce, nullptr,
                        fC->getFileId(), ts->VpiLineNo(), true);
      }
    }
    while (enum_name_declaration) {
      NodeId enumNameId = fC->Child(enum_name_declaration);
      const std::string_view enumName = fC->SymName(enumNameId);
      // A ranged member `name[hi:lo] = base` (or `name[N]`): the tree-shape
      // listener emits the range bounds as slIntConst children between the name
      // and the value.  Collect them; the value expression is the sibling that
      // follows.
      NodeId enumValueId = fC->Sibling(enumNameId);
      std::vector<int64_t> rangeBounds;
      while (enumValueId && fC->Type(enumValueId) == VObjectType::slIntConst) {
        rangeBounds.push_back(parseEnumRangeBound(fC->SymName(enumValueId)));
        enumValueId = fC->Sibling(enumValueId);
      }
      Value* value = nullptr;
      if (enumValueId) {
        any* exp = compileExpression(scope, fC, enumValueId, compileDesign,
                                     reduce, pstmt, nullptr);
        if (exp && (exp->UhdmType() == uhdmconstant)) {
          constant* c = (constant*)exp;
          value = m_exprBuilder.fromVpiValue(c->VpiValue(), c->VpiSize());
          bool invalidValue = false;
          int32_t ct = c->VpiConstType();
          if (ct == vpiIntConst || ct == vpiUIntConst || ct == vpiDecConst ||
              ct == vpiBinaryConst || ct == vpiHexConst || ct == vpiOctConst) {
            UHDM::ExprEval eval;
            int64_t v = eval.get_value(invalidValue, c);
            if (!invalidValue) val = v;
          }
        } else {
          // Muted: a module parameter (`enum {A = P}`) is not a value of
          // the module DEFINITION and was reported as an undefined variable
          // (EL0514) although the fallback below resolves it.
          value = m_exprBuilder.evalExpr(fC, enumValueId, scope, true);
          // ExprBuilder has no size-cast (`(W+1)'('d4)`, even `3'('d2)`)
          // and forcing the invalid result valid published 0 for every such
          // member: SCR1's scr1_dm type_scr1_abs_err_e ABS_ERR_CMD /
          // ABS_ERR_NOHALT / ABS_ERR_EXCEPTION all read as ABS_ERR_NONE.
          // Reduce the compiled expression instead when the evaluator gave
          // up.
          if (!value->isValid()) {
            if (any* red =
                    compileExpression(scope, fC, enumValueId, compileDesign,
                                      Reduce::Yes, pstmt, nullptr)) {
              if (red->UhdmType() == uhdmconstant) {
                constant* c = (constant*)red;
                if (!c->VpiValue().empty()) {
                  if (Value* v2 = m_exprBuilder.fromVpiValue(c->VpiValue(),
                                                             c->VpiSize())) {
                    if (v2->isValid()) {
                      value = v2;
                      bool invalidValue = false;
                      UHDM::ExprEval eval;
                      int64_t v = eval.get_value(invalidValue, c);
                      if (!invalidValue) val = v;
                    }
                  }
                }
              }
            }
          }
          // Still unresolved: report it (a genuinely undeclared name).
          if (!value->isValid())
            m_exprBuilder.getValueFactory().deleteValue(
                m_exprBuilder.evalExpr(fC, enumValueId, scope, false));
          value->setValid();
        }
      }
      if (value == nullptr) {
        value = m_exprBuilder.getValueFactory().newLValue();
        value->set(val, Value::Type::Integer, baseSize);
      }
      if (rangeBounds.empty()) {
        // Ordinary (non-ranged) enum member — unchanged behaviour.
        the_enum->addValue(enumName, fC->Line(enumNameId), value);
        val++;
        if (scope) scope->setValue(enumName, value, m_exprBuilder);
        Variable* variable =
            new Variable(type, fC, enumValueId, InvalidNodeId, enumName);
        if (scope) scope->addVariable(variable);

        enum_const* econst = s.MakeEnum_const();
        econst->VpiName(enumName);
        econst->VpiParent(enum_t);
        fC->populateCoreMembers(enum_name_declaration, enum_name_declaration,
                                econst);
        econst->VpiValue(value->uhdmValue());
        if (enumValueId) {
          if (any* exp =
                  compileExpression(scope, fC, enumValueId, compileDesign,
                                    reduce, econst, nullptr)) {
            UHDM::ExprEval eval;
            econst->VpiDecompile(eval.prettyPrint(exp));
          }
        } else {
          econst->VpiDecompile(value->decompiledValue());
        }
        econst->VpiSize(value->getSize());
        econsts->push_back(econst);
      } else {
        // Ranged member `name[hi:lo] = base` → indexed constants
        // name<firstIdx>..name<lastIdx>, `base` assigned to the first index and
        // incrementing.  `name[N]` (single bound) → name0..name(N-1).
        int64_t firstIdx = 0;
        int64_t lastIdx = 0;
        if (rangeBounds.size() == 1) {
          firstIdx = 0;
          lastIdx = rangeBounds[0] - 1;
        } else {
          firstIdx = rangeBounds[0];
          lastIdx = rangeBounds[1];
        }
        const int64_t step = (lastIdx >= firstIdx) ? 1 : -1;
        const int64_t baseInt = val;  // numeric value of the first index
        for (int64_t i = firstIdx;; i += step) {
          const std::string nm =
              std::string(enumName).append(std::to_string(i));
          Value* v = m_exprBuilder.getValueFactory().newLValue();
          v->set(baseInt + (i - firstIdx) * step, Value::Type::Integer,
                 baseSize);
          the_enum->addValue(nm, fC->Line(enumNameId), v);
          if (scope) scope->setValue(nm, v, m_exprBuilder);
          Variable* variable =
              new Variable(type, fC, enumValueId, InvalidNodeId, nm);
          if (scope) scope->addVariable(variable);

          enum_const* econst = s.MakeEnum_const();
          econst->VpiName(nm);
          econst->VpiParent(enum_t);
          fC->populateCoreMembers(enum_name_declaration, enum_name_declaration,
                                  econst);
          econst->VpiValue(v->uhdmValue());
          econst->VpiDecompile(v->decompiledValue());
          econst->VpiSize(v->getSize());
          econsts->push_back(econst);
          if (i == lastIdx) break;
        }
        val = baseInt + (std::llabs(lastIdx - firstIdx) + 1);
      }
      enum_name_declaration = fC->Sibling(enum_name_declaration);
    }

    type->setDefinition(newTypeDef);
    if (scope) scope->insertTypeDef(newTypeDef);
    newType = newTypeDef;

  } else if (structType) {
  } else {
    bool forwardDeclaration = false;
    NodeId stype = fC->Child(data_type);
    if (fC->Type(stype) == VObjectType::paVIRTUAL) stype = fC->Sibling(stype);
    if (!stype && (fC->Type(data_type) == VObjectType::slStringConst)) {
      stype = data_type;
      if (!fC->Sibling(stype)) {
        name = fC->SymName(stype);
        forwardDeclaration = true;
      }
    }
    if ((fC->Type(stype) == VObjectType::slStringConst) ||
        fC->Type(stype) == VObjectType::paClass_scope) {
      TypeDef* newTypeDef =
          new TypeDef(fC, type_declaration, stype, name, forwardDeclaration);
      type->setDefinition(newTypeDef);
      if (scope) scope->insertTypeDef(newTypeDef);
      DummyType* dummy = new DummyType(fC, type_name, stype);
      newTypeDef->setDataType(dummy);
      newTypeDef->setDefinition(dummy);
      // Don't create the typespec here, as it is most likely going to be
      // incomplete at compilation time, except for packages and FileContent
      if ((reduce == Reduce::Yes) &&
          ((valuedcomponenti_cast<Package*>(scope) ||
            valuedcomponenti_cast<FileContent*>(scope)))) {
        UHDM::typespec* ts = compileTypespec(scope, fC, stype, compileDesign,
                                             reduce, nullptr, nullptr, false);
        if (ts && (ts->UhdmType() != uhdmclass_typespec) &&
            (ts->UhdmType() != uhdmunsupported_typespec)) {
          ElaboratorContext elaboratorContext(&s, false, true);
          typespec* tpclone =
              (typespec*)UHDM::clone_tree((any*)ts, &elaboratorContext);

          if (array_tps) {
            array_tps->Instance(scope->getUhdmInstance());
            array_tps->VpiName(name);
            if (array_tps->Elem_typespec() == nullptr) {
              ref_typespec* tpcloneRef = s.MakeRef_typespec();
              tpcloneRef->VpiParent(array_tps);
              array_tps->Elem_typespec(tpcloneRef);
            }
            array_tps->Elem_typespec()->Actual_typespec(tpclone);

            if (tpclone->Typedef_alias() == nullptr) {
              ref_typespec* tsRef = s.MakeRef_typespec();
              tsRef->VpiParent(tpclone);
              tpclone->Typedef_alias(tsRef);
            }
            tpclone->Typedef_alias()->Actual_typespec(ts);
            if (typespecs) typespecs->push_back(array_tps);
            newTypeDef->setTypespec(array_tps);
            dummy->setTypespec(array_tps);
            if (resolution_func) {
              array_tps->Resolution_func(resolution_func);
            } else if (!resolutionFunctionName.empty()) {
              scope->needLateResolutionFunction(resolutionFunctionName,
                                                array_tps);
            }
          } else if (packed_array_tps) {
            if (tpclone->UhdmType() == uhdmlogic_typespec) {
              logic_typespec* logic_array_tps = s.MakeLogic_typespec();
              logic_array_tps->Ranges(packed_array_tps->Ranges());
              logic_array_tps->Instance(scope->getUhdmInstance());
              logic_array_tps->VpiName(name);
              if (logic_array_tps->Elem_typespec() == nullptr) {
                ref_typespec* tpcloneRef = s.MakeRef_typespec();
                tpcloneRef->VpiParent(logic_array_tps);
                logic_array_tps->Elem_typespec(tpcloneRef);
              }
              logic_array_tps->Elem_typespec()->Actual_typespec(tpclone);
              if (resolution_func) {
                logic_array_tps->Resolution_func(resolution_func);
              } else if (!resolutionFunctionName.empty()) {
                scope->needLateResolutionFunction(resolutionFunctionName,
                                                  logic_array_tps);
              }
              if (tpclone->Typedef_alias() == nullptr) {
                ref_typespec* tsRef = s.MakeRef_typespec();
                tsRef->VpiParent(tpclone);
                tpclone->Typedef_alias(tsRef);
              }
              tpclone->Typedef_alias()->Actual_typespec(ts);
              if (typespecs) typespecs->push_back(logic_array_tps);
              newTypeDef->setTypespec(logic_array_tps);
              dummy->setTypespec(logic_array_tps);
            } else {
              if (ts->UhdmType() == uhdmpacked_array_typespec) {
                tpclone->Instance(scope->getUhdmInstance());
                tpclone->VpiName(name);
                if (tpclone->Typedef_alias() == nullptr) {
                  ref_typespec* tsRef = s.MakeRef_typespec();
                  tsRef->VpiParent(tpclone);
                  tpclone->Typedef_alias(tsRef);
                }
                tpclone->Typedef_alias()->Actual_typespec(ts);
                if (resolution_func) {
                  if (tpclone->UhdmType() == uhdmbit_typespec) {
                    bit_typespec* btps = (bit_typespec*)tpclone;
                    btps->Resolution_func(resolution_func);
                  } else if (tpclone->UhdmType() == uhdmlogic_typespec) {
                    logic_typespec* btps = (logic_typespec*)tpclone;
                    btps->Resolution_func(resolution_func);
                  } else if (tpclone->UhdmType() == uhdmstruct_typespec) {
                    struct_typespec* btps = (struct_typespec*)tpclone;
                    btps->Resolution_func(resolution_func);
                  }
                } else if (!resolutionFunctionName.empty()) {
                  scope->needLateResolutionFunction(resolutionFunctionName,
                                                    tpclone);
                }
                if (typespecs) typespecs->push_back(tpclone);
                newTypeDef->setTypespec(tpclone);
                dummy->setTypespec(tpclone);
              } else {
                packed_array_tps->Instance(scope->getUhdmInstance());
                packed_array_tps->VpiName(name);
                if (packed_array_tps->Elem_typespec() == nullptr) {
                  ref_typespec* tpcloneRef = s.MakeRef_typespec();
                  tpcloneRef->VpiParent(packed_array_tps);
                  packed_array_tps->Elem_typespec(tpcloneRef);
                }
                packed_array_tps->Elem_typespec()->Actual_typespec(tpclone);
                if (tpclone->Typedef_alias() == nullptr) {
                  ref_typespec* tsRef = s.MakeRef_typespec();
                  tsRef->VpiParent(tpclone);
                  tpclone->Typedef_alias(tsRef);
                }
                tpclone->Typedef_alias()->Actual_typespec(ts);
                if (resolution_func) {
                  packed_array_tps->Resolution_func(resolution_func);
                } else if (!resolutionFunctionName.empty()) {
                  scope->needLateResolutionFunction(resolutionFunctionName,
                                                    packed_array_tps);
                }
                if (typespecs) typespecs->push_back(packed_array_tps);
                newTypeDef->setTypespec(packed_array_tps);
                dummy->setTypespec(packed_array_tps);
              }
            }
          } else {
            tpclone->Instance(scope->getUhdmInstance());
            tpclone->VpiName(name);
            if (tpclone->Typedef_alias() == nullptr) {
              ref_typespec* tsRef = s.MakeRef_typespec();
              tsRef->VpiParent(tpclone);
              tpclone->Typedef_alias(tsRef);
            }
            tpclone->Typedef_alias()->Actual_typespec(ts);
            if (resolution_func) {
              if (tpclone->UhdmType() == uhdmbit_typespec) {
                bit_typespec* btps = (bit_typespec*)tpclone;
                btps->Resolution_func(resolution_func);
              } else if (tpclone->UhdmType() == uhdmlogic_typespec) {
                logic_typespec* btps = (logic_typespec*)tpclone;
                btps->Resolution_func(resolution_func);
              } else if (tpclone->UhdmType() == uhdmstruct_typespec) {
                struct_typespec* btps = (struct_typespec*)tpclone;
                btps->Resolution_func(resolution_func);
              }
            } else if (!resolutionFunctionName.empty()) {
              scope->needLateResolutionFunction(resolutionFunctionName,
                                                tpclone);
            }
            if (typespecs) typespecs->push_back(tpclone);
            newTypeDef->setTypespec(tpclone);
            dummy->setTypespec(tpclone);
          }
        }
      } else {
        dummy->setUnpackedTypespec(array_tps);
      }

      if (scope) scope->insertTypeDef(newTypeDef);
      newType = newTypeDef;
    } else {
      TypeDef* newTypeDef = new TypeDef(fC, type_declaration, stype, name);
      type->setDefinition(newTypeDef);
      if (scope) scope->insertTypeDef(newTypeDef);
      SimpleType* simple = new SimpleType(fC, type_name, stype);
      newTypeDef->setDataType(simple);
      newTypeDef->setDefinition(simple);
      if (UHDM::typespec* ts =
              compileTypespec(scope, fC, stype, compileDesign, reduce,
                              array_tps, nullptr, false)) {
        if (array_tps) {
          if (array_tps->Elem_typespec() == nullptr) {
            ref_typespec* tsRef = s.MakeRef_typespec();
            tsRef->VpiParent(array_tps);
            array_tps->Elem_typespec(tsRef);
          }
          array_tps->Elem_typespec()->Actual_typespec(ts);
          ts = array_tps;
        }
        if (resolution_func) {
          if (ts->UhdmType() == uhdmbit_typespec) {
            bit_typespec* btps = (bit_typespec*)ts;
            btps->Resolution_func(resolution_func);
          } else if (ts->UhdmType() == uhdmlogic_typespec) {
            logic_typespec* btps = (logic_typespec*)ts;
            btps->Resolution_func(resolution_func);
          } else if (ts->UhdmType() == uhdmstruct_typespec) {
            struct_typespec* btps = (struct_typespec*)ts;
            btps->Resolution_func(resolution_func);
          } else if (ts->UhdmType() == uhdmreal_typespec) {
            real_typespec* btps = (real_typespec*)ts;
            btps->Resolution_func(resolution_func);
          }
        } else if (!resolutionFunctionName.empty()) {
          scope->needLateResolutionFunction(resolutionFunctionName, ts);
        }

        if ((reduce == Reduce::Yes) &&
            (valuedcomponenti_cast<Package*>(scope))) {
          ts->Instance(scope->getUhdmInstance());
        }
        ts->VpiName(name);
        if (typespecs) typespecs->push_back(ts);
        simple->setTypespec(ts);
      }
      newType = newTypeDef;
    }
  }

  return newType;
}

bool CompileHelper::compileScopeBody(Scope* parent, Statement* parentStmt,
                                     const FileContent* fC,
                                     NodeId function_statement_or_null) {
  bool result = true;
  while (function_statement_or_null) {
    VObjectType nodeType = fC->Type(function_statement_or_null);
    switch (nodeType) {
      case VObjectType::paFunction_statement_or_null:
      case VObjectType::paStatement_or_null: {
        NodeId statement = fC->Child(function_statement_or_null);
        NodeId statement_item = fC->Child(statement);
        NodeId item = fC->Child(statement_item);
        VObjectType stmtType = fC->Type(item);
        switch (stmtType) {
          case VObjectType::paSubroutine_call_statement: {
            compileSubroutine_call(parent, parentStmt, fC, item);
            break;
          }
          case VObjectType::paSeq_block:
            compileSeqBlock_stmt(parent, parentStmt, fC, item);
            break;
          case VObjectType::paLoop_statement:
            compileLoop_stmt(parent, parentStmt, fC, item);
            break;
          default:  // stmtType
            break;
        }
        break;
      }
      case VObjectType::paStatement: {
        NodeId statement = function_statement_or_null;
        NodeId statement_item = fC->Child(statement);
        NodeId item = fC->Child(statement_item);
        VObjectType stmtType = fC->Type(item);
        switch (stmtType) {
          case VObjectType::paSubroutine_call_statement: {
            compileSubroutine_call(parent, parentStmt, fC, item);
            break;
          }
          case VObjectType::paSeq_block:
            compileSeqBlock_stmt(parent, parentStmt, fC, item);
            break;
          case VObjectType::paLoop_statement:
            compileLoop_stmt(parent, parentStmt, fC, item);
            break;
          default:  // stmtType
            break;
        }
        break;
      } break;
      case VObjectType::paBlock_item_declaration:
        compileScopeVariable(parent, fC, function_statement_or_null);
        break;
      case VObjectType::paSuper_dot_new: {
        NodeId list_of_arguments = fC->Sibling(function_statement_or_null);
        NodeId expression = fC->Child(list_of_arguments);
        std::vector<SubRoutineArg*> args;
        while (expression) {
          SubRoutineArg* arg = new SubRoutineArg(expression, nullptr);
          args.push_back(arg);
          expression = fC->Sibling(expression);
        }
        std::vector<NodeId> var_chain;
        var_chain.push_back(function_statement_or_null);
        SubRoutineCallStmt* stmt = new SubRoutineCallStmt(
            parent, parentStmt, fC, function_statement_or_null,
            VObjectType::paSubroutine_call_statement, var_chain, "new", args,
            false, false);
        parent->addStmt(stmt);
        if (parentStmt) parentStmt->addStatement(stmt);
        break;
      }
      default:
        break;
    }
    function_statement_or_null = fC->Sibling(function_statement_or_null);
  }

  return result;
}

bool CompileHelper::compileSubroutine_call(Scope* parent, Statement* parentStmt,
                                           const FileContent* fC,
                                           NodeId subroutine_call_statement) {
  /*
  n<d> u<44> t<StringConst> p<48> s<45> l<15>
  n<> u<45> t<Constant_bit_select> p<48> s<46> l<15>
  n<get_current_item> u<46> t<StringConst> p<48> s<47> l<15>
  n<> u<47> t<List_of_arguments> p<48> l<15>
  n<> u<48> t<Subroutine_call> p<49> c<44> l<15>
  n<> u<49> t<Subroutine_call_statement> p<50> c<48> l<15>
  n<> u<50> t<Statement_item> p<51> c<49> l<15>
  n<> u<51> t<Statement> p<52> c<50> l<15>
  n<> u<52> t<Function_statement_or_null> p<61> c<51> s<59> l<15>
  n<foo> u<53> t<StringConst> p<55> s<54> l<16>
  n<> u<54> t<List_of_arguments> p<55> l<16>
  n<> u<55> t<Subroutine_call> p<56> c<53> l<16>
  n<> u<56> t<Subroutine_call_statement> p<57> c<55> l<16>
  n<> u<57> t<Statement_item> p<58> c<56> l<16>
  n<> u<58> t<Statement> p<59> c<57> l<16>
  n<> u<59> t<Function_statement_or_null> p<61> c<58> s<60> l<16>
   */
  std::vector<NodeId> var_chain;
  NodeId subroutine_call = fC->Child(subroutine_call_statement);
  NodeId base_name = fC->Child(subroutine_call);
  NodeId next_name = base_name;
  bool static_call = false;
  bool system_call = false;
  if (fC->Type(base_name) == VObjectType::paDollar_keyword) {
    // system calls
    base_name = fC->Sibling(base_name);
    next_name = base_name;
    system_call = true;
  } else if (fC->Type(base_name) == VObjectType::paImplicit_class_handle) {
    next_name = fC->Sibling(base_name);
    base_name = fC->Child(base_name);
    var_chain.push_back(base_name);
  } else if (fC->Type(base_name) == VObjectType::paClass_scope) {
    next_name = fC->Sibling(base_name);
    base_name = fC->Child(base_name);
    base_name = fC->Child(base_name);
    while (base_name) {
      VObjectType ntype = fC->Type(base_name);
      if (ntype == VObjectType::paParameter_value_assignment) {
        base_name = fC->Sibling(base_name);
      }
      if (!base_name) break;
      var_chain.push_back(base_name);
      base_name = fC->Sibling(base_name);
    }
    static_call = true;
  }
  while (next_name) {
    VObjectType ntype = fC->Type(next_name);
    if (ntype == VObjectType::paConstant_bit_select) {
      next_name = fC->Sibling(next_name);
    }
    if (ntype == VObjectType::paSelect) {
      next_name = fC->Sibling(next_name);
    }
    if (!next_name) break;
    if (ntype == VObjectType::paList_of_arguments) {
      break;
    }
    var_chain.push_back(next_name);

    next_name = fC->Sibling(next_name);
  }
  const std::string_view funcName =
      fC->SymName(var_chain[var_chain.size() - 1]);
  var_chain.pop_back();

  NodeId list_of_arguments = next_name;
  NodeId expression = fC->Child(list_of_arguments);
  std::vector<SubRoutineArg*> args;
  while (expression) {
    SubRoutineArg* arg = new SubRoutineArg(expression, nullptr);
    args.push_back(arg);
    expression = fC->Sibling(expression);
  }

  SubRoutineCallStmt* stmt = new SubRoutineCallStmt(
      parent, parentStmt, fC, subroutine_call,
      VObjectType::paSubroutine_call_statement, var_chain, funcName, args,
      static_call, system_call);
  parent->addStmt(stmt);
  if (parentStmt) parentStmt->addStatement(stmt);
  return true;
}

bool CompileHelper::compileSeqBlock_stmt(Scope* parent, Statement* parentStmt,
                                         const FileContent* fC,
                                         NodeId seq_block) {
  NodeId item = fC->Child(seq_block);
  std::string name;
  SeqBlock* block = new SeqBlock(name, parent, parentStmt, fC, seq_block);
  parent->addScope(block);
  parent->addStmt(block);
  if (parentStmt) parentStmt->addStatement(block);
  compileScopeBody(block, block, fC, item);
  return true;
}

bool CompileHelper::compileLoop_stmt(Scope* parent, Statement* parentStmt,
                                     const FileContent* fC,
                                     NodeId loop_statement) {
  NodeId loop = fC->Child(loop_statement);
  switch (fC->Type(loop)) {
    case VObjectType::paFOR:
      compileForLoop_stmt(parent, parentStmt, fC, fC->Sibling(loop));
      break;
    case VObjectType::paFOREACH:
      compileForeachLoop_stmt(parent, parentStmt, fC, fC->Sibling(loop));
      break;
    default:
      break;
  }
  return true;
}

bool CompileHelper::compileForeachLoop_stmt(
    Scope* parent, Statement* parentStmt, const FileContent* fC,
    NodeId ps_or_hierarchical_array_identifier) {
  NodeId loop_variables = fC->Sibling(ps_or_hierarchical_array_identifier);
  NodeId statement = fC->Sibling(loop_variables);
  ForeachLoopStmt* stmt = new ForeachLoopStmt(
      "", fC->Child(ps_or_hierarchical_array_identifier), parent, parentStmt,
      fC, ps_or_hierarchical_array_identifier,
      VObjectType::paPs_or_hierarchical_array_identifier);
  parent->addStmt(stmt);
  parent->addScope(stmt);
  loop_variables = fC->Child(loop_variables);
  while (loop_variables) {
    stmt->addIteratorId(loop_variables);
    loop_variables = fC->Sibling(loop_variables);
  }
  if (parentStmt) parentStmt->addStatement(stmt);
  compileScopeBody(parent, stmt, fC, statement);

  return true;
}

bool CompileHelper::compileForLoop_stmt(Scope* parent, Statement* parentStmt,
                                        const FileContent* fC,
                                        NodeId first_node) {
  VObjectType init_type = fC->Type(first_node);
  NodeId for_initialization;
  NodeId expression;
  NodeId for_step;
  NodeId statement_or_null;
  NodeId itr_data_type;
  ForLoopStmt* stmt = nullptr;
  if (init_type == VObjectType::paStatement_or_null) {
    // for ( ; ; )
    statement_or_null = first_node;
    stmt = new ForLoopStmt("", parent, parentStmt, fC, first_node,
                           VObjectType::paStatement_or_null);
  } else if (init_type == VObjectType::paFor_initialization) {
    // for ( int32_t i = 0; xxx ; xxx )
    for_initialization = first_node;
    expression = fC->Sibling(for_initialization);
    if (fC->Type(expression) == VObjectType::paExpression)
      for_step = fC->Sibling(expression);
    else {
      for_step = expression;
      expression = InvalidNodeId;
    }
    if (fC->Type(for_step) == VObjectType::paFor_step)
      statement_or_null = fC->Sibling(for_step);
    else {
      statement_or_null = for_step;
      for_step = InvalidNodeId;
    }
    stmt = new ForLoopStmt("", parent, parentStmt, fC, for_initialization,
                           VObjectType::paFor_initialization);
    NodeId for_variable_declaration = fC->Child(for_initialization);
    if (for_variable_declaration)
      itr_data_type = fC->Child(for_variable_declaration);
    NodeId the_data_type = fC->Child(itr_data_type);
    VObjectType the_type = fC->Type(the_data_type);
    stmt->setIteratorType(the_type);
  } else if (init_type == VObjectType::paExpression) {
    // for ( ; i < 1 ; xxx )
    expression = first_node;
    for_step = fC->Sibling(expression);
    if (fC->Type(for_step) == VObjectType::paFor_step)
      statement_or_null = fC->Sibling(for_step);
    else {
      statement_or_null = for_step;
      for_step = InvalidNodeId;
    }
    stmt = new ForLoopStmt("", parent, parentStmt, fC, first_node,
                           VObjectType::paExpression);
  }
  parent->addStmt(stmt);
  parent->addScope(stmt);

  if (expression) stmt->setConditionId(expression);

  if (itr_data_type) {
    NodeId iterator = fC->Sibling(itr_data_type);
    while (iterator) {
      NodeId expression = fC->Sibling(iterator);
      if (expression) {
        stmt->addIteratorId(iterator, expression);
        iterator = fC->Sibling(expression);
      } else {
        stmt->addIteratorId(iterator, InvalidNodeId);
        break;
      }
    }
  }

  if (for_step) {
    NodeId for_step_assignment = fC->Child(for_step);
    while (for_step_assignment) {
      NodeId incr = fC->Child(for_step_assignment);
      stmt->addIteratorStepId(incr);
      for_step_assignment = fC->Sibling(for_step_assignment);
    }
  }

  if (parentStmt) parentStmt->addStatement(stmt);
  compileScopeBody(parent, stmt, fC, statement_or_null);

  return true;
}

bool CompileHelper::compileScopeVariable(Scope* parent, const FileContent* fC,
                                         NodeId id) {
  NodeId data_declaration = fC->Child(id);
  NodeId var_decl = fC->Child(data_declaration);
  VObjectType type = fC->Type(data_declaration);
  if (type == VObjectType::paData_declaration) {
    /*
   n<A> u<3> t<StringConst> p<37> s<12> l<5>
   n<> u<4> t<IntegerAtomType_Int> p<5> l<6>
   n<> u<5> t<Data_type> p<9> c<4> s<8> l<6>
   n<size> u<6> t<StringConst> p<7> l<6>
   n<> u<7> t<Variable_decl_assignment> p<8> c<6> l<6>
   n<> u<8> t<List_of_variable_decl_assignments> p<9> c<7> l<6>
   n<> u<9> t<Variable_declaration> p<10> c<5> l<6>
   n<> u<10> t<Data_declaration> p<11> c<9> l<6>
   n<> u<11> t<Class_property> p<12> c<10> l<6>
   n<> u<12> t<Class_item> p<37> c<11> s<35> l<6>
     */
    VObjectType var_type = fC->Type(var_decl);
    if (var_type == VObjectType::paLifetime_Static) {
      var_decl = fC->Sibling(var_decl);
      var_type = fC->Type(var_decl);
    }
    if (var_type == VObjectType::paVariable_declaration) {
      NodeId data_type = fC->Child(var_decl);
      NodeId node_type = fC->Child(data_type);
      VObjectType the_type = fC->Type(node_type);
      std::string typeName;
      if (the_type == VObjectType::slStringConst) {
        typeName = fC->SymName(node_type);
      } else if (the_type == VObjectType::paClass_scope) {
        NodeId class_type = fC->Child(node_type);
        NodeId class_name = fC->Child(class_type);
        typeName = fC->SymName(class_name);
        typeName += "::";
        NodeId symb_id = fC->Sibling(node_type);
        typeName += fC->SymName(symb_id);
      } else {
        typeName = VObject::getTypeName(the_type);
      }
      DataType* datatype = parent->getUsedDataType(typeName);
      if (!datatype) {
        DataType* type =
            new DataType(fC, node_type, typeName, fC->Type(node_type));
        parent->insertUsedDataType(typeName, type);
        datatype = parent->getUsedDataType(typeName);
      }

      NodeId list_of_variable_decl_assignments = fC->Sibling(data_type);
      NodeId variable_decl_assignment =
          fC->Child(list_of_variable_decl_assignments);
      while (variable_decl_assignment) {
        NodeId var = fC->Child(variable_decl_assignment);
        VObjectType varType = fC->Type(var);
        NodeId range = fC->Sibling(var);
        if (varType == VObjectType::paList_of_arguments) {
          // new ()
        } else {
          const std::string_view varName = fC->SymName(var);

          Variable* previous = parent->getVariable(varName);
          if (previous) {
            Location loc1(fC->getFileId(var), fC->Line(var), fC->Column(var),
                          m_symbols->registerSymbol(varName));
            const FileContent* prevFile = previous->getFileContent();
            NodeId prevNode = previous->getNodeId();
            Location loc2(prevFile->getFileId(prevNode),
                          prevFile->Line(prevNode), prevFile->Column(prevNode),
                          m_symbols->registerSymbol(varName));
            Error err(ErrorDefinition::COMP_MULTIPLY_DEFINED_VARIABLE, loc1,
                      loc2);
            m_errors->addError(err);
          }

          Variable* variable = new Variable(datatype, fC, var, range, varName);
          parent->addVariable(variable);
        }

        variable_decl_assignment = fC->Sibling(variable_decl_assignment);
      }
    } else if (var_type == VObjectType::paType_declaration) {
      // compile_type_declaration_(fC, var_decl);
    }
  }

  return true;
}

VObjectType getSignalType(const FileContent* fC, NodeId net_port_type,
                          NodeId& Packed_dimension, bool& is_signed,
                          bool& is_var, NodeId& nodeType) {
  Packed_dimension = InvalidNodeId;
  is_signed = false;
  is_var = false;
  VObjectType signal_type = VObjectType::paData_type_or_implicit;
  if (net_port_type) {
    NodeId data_type_or_implicit = fC->Child(net_port_type);
    VObjectType the_type = fC->Type(data_type_or_implicit);
    if (the_type == VObjectType::paNetType_Wire ||
        the_type == VObjectType::paNetType_Wand ||
        the_type == VObjectType::paNetType_Uwire ||
        the_type == VObjectType::paNetType_Wor ||
        the_type == VObjectType::paNetType_Tri ||
        the_type == VObjectType::paNetType_TriAnd ||
        the_type == VObjectType::paNetType_TriOr ||
        the_type == VObjectType::paNetType_Tri1 ||
        the_type == VObjectType::paNetType_Tri0 ||
        the_type == VObjectType::paNetType_TriReg ||
        the_type == VObjectType::paNetType_Supply0 ||
        the_type == VObjectType::paNetType_Supply1 ||
        the_type == VObjectType::paImplicit_data_type) {
      signal_type = the_type;
      if (the_type == VObjectType::paImplicit_data_type) {
        // Interconnect
        Packed_dimension = fC->Child(data_type_or_implicit);
        if (fC->Type(Packed_dimension) == VObjectType::paSigning_Signed) {
          is_signed = true;
        }
        if (fC->Type(Packed_dimension) != VObjectType::paPacked_dimension) {
          Packed_dimension = InvalidNodeId;
        }
      }
      data_type_or_implicit = fC->Sibling(data_type_or_implicit);
      if (data_type_or_implicit) {
        Packed_dimension = fC->Child(data_type_or_implicit);
      }
    }
    NodeId data_type = fC->Child(data_type_or_implicit);
    if (data_type) {
      VObjectType the_type = fC->Type(data_type);
      if (the_type == VObjectType::paVar_type) {
        is_var = true;
        data_type_or_implicit = fC->Sibling(data_type);
        data_type = fC->Child(data_type_or_implicit);
        if (data_type)
          the_type = fC->Type(data_type);
        else
          nodeType = data_type_or_implicit;
      }
      if (the_type == VObjectType::paData_type) {
        NodeId integer_vector_type = fC->Child(data_type);
        the_type = fC->Type(integer_vector_type);
        if (the_type == VObjectType::paIntVec_TypeBit ||
            the_type == VObjectType::paIntVec_TypeLogic ||
            the_type == VObjectType::paIntVec_TypeReg ||
            the_type == VObjectType::slStringConst ||
            the_type == VObjectType::paClass_scope ||
            the_type == VObjectType::paIntegerAtomType_Int ||
            the_type == VObjectType::paIntegerAtomType_Integer ||
            the_type == VObjectType::paIntegerAtomType_Shortint ||
            the_type == VObjectType::paIntegerAtomType_LongInt ||
            the_type == VObjectType::paIntegerAtomType_Byte ||
            the_type == VObjectType::paString_type) {
          if (the_type == VObjectType::paIntegerAtomType_Int ||
              the_type == VObjectType::paIntegerAtomType_Shortint ||
              the_type == VObjectType::paIntegerAtomType_LongInt ||
              the_type == VObjectType::paIntegerAtomType_Byte ||
              the_type == VObjectType::paIntegerAtomType_Integer) {
            is_signed = true;
          }

          if (the_type == VObjectType::slStringConst) {
            const std::string_view tname = fC->SymName(integer_vector_type);
            if (tname == "logic") {
              the_type = VObjectType::paIntVec_TypeLogic;
            } else if (tname == "bit") {
              the_type = VObjectType::paIntVec_TypeBit;
            } else if (tname == "byte") {
              the_type = VObjectType::paIntegerAtomType_Byte;
              is_signed = true;
            }
          }
          signal_type = the_type;
          nodeType = integer_vector_type;
          if (the_type != VObjectType::paClass_scope)
            Packed_dimension = fC->Sibling(integer_vector_type);
          else
            Packed_dimension = fC->Sibling(fC->Sibling(integer_vector_type));
        }
      } else if (the_type == VObjectType::paSigning_Signed) {
        Packed_dimension = fC->Sibling(data_type);
        is_signed = true;
      } else if (the_type == VObjectType::paSigning_Unsigned) {
        Packed_dimension = fC->Sibling(data_type);
        is_signed = false;
      } else if (the_type == VObjectType::paPacked_dimension) {
        Packed_dimension = data_type;
      }

      if (fC->Type(Packed_dimension) == VObjectType::paSigning_Signed) {
        Packed_dimension = fC->Sibling(Packed_dimension);
        is_signed = true;
      } else if (fC->Type(Packed_dimension) ==
                 VObjectType::paSigning_Unsigned) {
        Packed_dimension = fC->Sibling(Packed_dimension);
        is_signed = false;
      }
    }
  }
  return signal_type;
}

void setDirectionAndType(DesignComponent* component, const FileContent* fC,
                         NodeId signal, VObjectType type,
                         VObjectType signal_type, NodeId packed_dimension,
                         bool is_signed, bool is_var, NodeId nodeType,
                         UHDM::VectorOfattribute* attributes) {
  ModuleDefinition* module =
      valuedcomponenti_cast<ModuleDefinition*>(component);
  VObjectType dir_type = VObjectType::slNoType;
  if (type == VObjectType::paInput_declaration)
    dir_type = VObjectType::paPortDir_Inp;
  else if (type == VObjectType::paOutput_declaration)
    dir_type = VObjectType::paPortDir_Out;
  else if (type == VObjectType::paInout_declaration)
    dir_type = VObjectType::paPortDir_Inout;

  if (module) {
    while (signal) {
      bool found = false;
      // A non-ANSI port with an explicit name and an internal expression
      // (IEEE 1800-2023 23.2.2.1), `.y(out[3:0])` / `.bus({hi, lo})`: the
      // declaration `output [7:0] out;` gives the port its DIRECTION, and
      // may do so for several ports (`.y(out[3:0]), .z(out[7:4])`) -- the
      // walk used to stop at the first match, leaving z "of unspecified
      // type" (CP0340).  Every name the expression references counts, not
      // only the first.  The width is the expression's, so nothing else is
      // copied, and the declared name is an internal signal, not a port.
      bool referenced = false;
      for (Signal* port : module->getPorts()) {
        if (!port->isExplicitlyNamed()) continue;
        if (port->getName() == fC->SymName(signal)) continue;
        NodeId pexp = port->getPortExpression();
        bool refs = false;
        if (fC->Type(pexp) == VObjectType::slStringConst) {
          refs = fC->SymName(pexp) == fC->SymName(signal);
        } else if (fC->Type(pexp) == VObjectType::paPort_expression) {
          for (NodeId ref = fC->Child(pexp); ref && !refs;
               ref = fC->Sibling(ref)) {
            if (fC->Type(ref) == VObjectType::paPort_reference &&
                fC->SymName(fC->Child(ref)) == fC->SymName(signal))
              refs = true;
          }
        }
        if (refs) {
          referenced = true;
          port->setStatic();
          port->setDirection(dir_type);
          // An untyped port is looked up as an INTERFACE type name
          // (CP0317 "Undefined type"); it is a net of the declared kind.
          if (port->getType() == VObjectType::slNoType)
            port->setType(signal_type);
        }
      }
      for (Signal* port : module->getPorts()) {
        std::string_view port_name = port->getName();
        if (port_name == fC->SymName(signal)) {
          found = true;
        }
        // An explicit port named like the declaration itself,
        // `.A(A[2:1])` + `input [2:1] A;`, keeps the full match below.
        if (port->isExplicitlyNamed() && port_name != fC->SymName(signal)) {
          if (fC->Type(port->getPortExpression()) ==
              VObjectType::slStringConst) {
            port_name = fC->SymName(port->getPortExpression());
          } else if (fC->Type(port->getPortExpression()) ==
                     VObjectType::paPort_expression) {
            NodeId Port_reference = fC->Child(port->getPortExpression());
            NodeId Actual = fC->Child(Port_reference);
            // Only a BARE reference, `.X(int_name)`, is the declared signal
            // itself; a select or a concatenation takes only the direction
            // (above).
            NodeId sel = fC->Sibling(Actual);
            NodeId bit = sel ? fC->Child(sel) : InvalidNodeId;
            const bool bare =
                !fC->Sibling(Port_reference) &&
                (!sel || (fC->Type(sel) == VObjectType::paConstant_select &&
                          (!bit || (fC->Type(bit) ==
                                        VObjectType::paConstant_bit_select &&
                                    !fC->Child(bit) && !fC->Sibling(bit)))));
            port_name = bare ? fC->SymName(Actual) : std::string_view();
          }
        }
        if (!port_name.empty() && port_name == fC->SymName(signal)) {
          port->setStatic();
          if (is_signed) port->setSigned();
          NodeId unpacked_dimension = fC->Sibling(signal);
          if (fC->Type(unpacked_dimension) ==
              VObjectType::paUnpacked_dimension) {
            port->setUnpackedDimension(unpacked_dimension);
          } else if (fC->Type(unpacked_dimension) ==
                     VObjectType::paVariable_dimension) {
            // Same Variable_dimension wrapper for a non-ANSI `var` port.
            NodeId inner = fC->Child(unpacked_dimension);
            if (fC->Type(inner) == VObjectType::paUnpacked_dimension) {
              port->setUnpackedDimension(inner);
            }
          }
          if (fC->Type(unpacked_dimension) ==
              VObjectType::paConstant_expression) {
            port->setDefaultValue(unpacked_dimension);
          }
          if (attributes) port->attributes(attributes);
          port->setPackedDimension(packed_dimension);
          port->setDirection(dir_type);
          if (signal_type != VObjectType::paData_type_or_implicit) {
            port->setType(signal_type);
          }
          if (nodeType) {
            port->setTypespecId(nodeType);
          }
          if (is_var) port->setVar();
          break;
        }
      }
      if (found == false) {
        Signal* sig = new Signal(
            fC, signal, signal_type, packed_dimension, dir_type, nodeType,
            /* unpackedDimension */ InvalidNodeId, is_signed);
        sig->setStatic();
        if (is_var) sig->setVar();
        if (attributes) sig->attributes(attributes);
        // A name only an explicit port's expression references is an
        // internal signal of the module, not one more port.
        if (!referenced) component->getPorts().push_back(sig);
        component->getSignals().push_back(sig);
      }
      signal = fC->Sibling(signal);

      while (fC->Type(signal) == VObjectType::paVariable_dimension) {
        signal = fC->Sibling(signal);
      }

      if (fC->Type(signal) == VObjectType::paConstant_expression) {
        signal = fC->Sibling(signal);
      }

      if (fC->Type(signal) == VObjectType::paUnpacked_dimension) {
        break;
      }
    }
    return;
  }
  Program* program = valuedcomponenti_cast<Program*>(component);
  if (program) {
    while (signal) {
      for (auto& port : program->getPorts()) {
        if (port->getName() == fC->SymName(signal)) {
          port->setDirection(dir_type);
          if (signal_type != VObjectType::paData_type_or_implicit)
            port->setType(signal_type);
          break;
        }
      }
      signal = fC->Sibling(signal);
    }
  }
}

bool CompileHelper::compilePortDeclaration(DesignComponent* component,
                                           const FileContent* fC, NodeId id,
                                           CompileDesign* compileDesign,
                                           VObjectType& port_direction,
                                           bool hasNonNullPort) {
  VObjectType type = fC->Type(id);
  switch (type) {
    case VObjectType::paPort: {
      /*
        n<mem_if> u<3> t<StringConst> p<6> s<5> l<1>
        n<> u<4> t<Constant_bit_select> p<5> l<1>
        n<> u<5> t<Constant_select> p<6> c<4> l<1>
        n<> u<6> t<Port_reference> p<11> c<3> s<10> l<1>
        n<mif> u<7> t<StringConst> p<10> s<9> l<1>
        n<> u<8> t<Constant_bit_select> p<9> l<1>
        n<> u<9> t<Constant_select> p<10> c<8> l<1>
        n<> u<10> t<Port_reference> p<11> c<7> l<1>
        n<> u<11> t<Port_expression> p<12> c<6> l<1>
        n<> u<12> t<Port> p<13> c<11> l<1>
       */

      NodeId Port_expression = fC->Child(id);
      if (Port_expression &&
          (fC->Type(Port_expression) == VObjectType::paPort_expression)) {
        NodeId if_type = fC->Child(Port_expression);
        if (fC->Type(if_type) == VObjectType::paPort_reference) {
          NodeId if_type_name_s = fC->Child(if_type);
          NodeId if_name = fC->Sibling(if_type);
          if (if_name) {
            NodeId if_name_s = fC->Child(if_name);
            Signal* signal =
                new Signal(fC, if_name_s, if_type_name_s, VObjectType::slNoType,
                           InvalidNodeId, false);
            signal->setStatic();
            component->getPorts().push_back(signal);
          } else {
            Signal* signal = new Signal(fC, if_type_name_s,
                                        VObjectType::paData_type_or_implicit,
                                        port_direction, InvalidNodeId, false);
            signal->setStatic();
            component->getPorts().push_back(signal);
          }
        }
      } else if (Port_expression &&
                 (fC->Type(Port_expression) == VObjectType::slStringConst)) {
        // Non-ansi explicitly named port: mod (.X(int_name))
        NodeId explicitName = Port_expression;
        Port_expression = fC->Sibling(Port_expression);
        NodeId Port_reference = fC->Child(Port_expression);
        NodeId Actual = fC->Child(Port_reference);
        // A single reference with a SELECT, `.y(out[3:0])`, is an
        // expression too: storing only the name connected all of `out`.
        NodeId sel = fC->Sibling(Actual);
        NodeId selItem = sel ? fC->Child(sel) : InvalidNodeId;
        const bool hasSelect =
            selItem && (fC->Child(selItem) || fC->Sibling(selItem));
        if (fC->Sibling(Port_reference) || hasSelect) {
          Actual = Port_expression;
        }
        Signal* signal = new Signal(fC, explicitName, Actual);
        signal->setExplicitlyNamed();
        component->getPorts().push_back(signal);
      } else {
        if (hasNonNullPort) {
          // Null port
          Signal* signal =
              new Signal(fC, id, VObjectType::slNoType, VObjectType::slNoType,
                         InvalidNodeId, false);
          signal->setStatic();
          component->getPorts().push_back(signal);
        }
      }
      break;
    }
    case VObjectType::paPort_declaration: {
      /*
          n<Configuration> u<21> t<StringConst> p<22> l<7>
          n<> u<22> t<Interface_identifier> p<26> c<21> s<25> l<7>
          n<cfg> u<23> t<StringConst> p<24> l<7>
          n<> u<24> t<Interface_identifier> p<25> c<23> l<7>
          n<> u<25> t<List_of_interface_identifiers> p<26> c<24> l<7>
          n<> u<26> t<Interface_port_declaration> p<27> c<22> l<7>
          n<> u<27> t<Port_declaration> p<28> c<26> l<7>
       */
      NodeId subNode = fC->Child(id);
      VObjectType subType = fC->Type(subNode);
      UHDM::VectorOfattribute* attributes = nullptr;
      if (subType == VObjectType::paAttribute_instance) {
        attributes =
            compileAttributes(component, fC, subNode, compileDesign, nullptr);
        while (fC->Type(subNode) == VObjectType::paAttribute_instance) {
          subNode = fC->Sibling(subNode);
          subType = fC->Type(subNode);
        }
      }
      switch (subType) {
        case VObjectType::paInterface_port_declaration: {
          /*
          n<DD2> u<12> t<StringConst> p<13> l<16>
          n<> u<13> t<Interface_identifier> p<17> c<12> s<16> l<16>
          n<toto2> u<14> t<StringConst> p<15> l<16>
          n<> u<15> t<Interface_identifier> p<16> c<14> l<16>
          n<> u<16> t<List_of_interface_identifiers> p<17> c<15> l<16>
          n<> u<17> t<Interface_port_declaration> p<18> c<13> l<16>
          n<> u<18> t<Port_declaration> p<19> c<17> l<16>
          */
          NodeId type_identifier = fC->Child(subNode);
          NodeId interfIdName = fC->Child(type_identifier);

          NodeId list_of_interface_identifiers = fC->Sibling(type_identifier);
          NodeId interface_identifier =
              fC->Child(list_of_interface_identifiers);
          while (interface_identifier) {
            NodeId identifier = fC->Child(interface_identifier);
            NodeId Unpacked_dimension = fC->Sibling(interface_identifier);
            NodeId unpackedDimension;
            if (fC->Type(Unpacked_dimension) ==
                VObjectType::paUnpacked_dimension) {
              interface_identifier = fC->Sibling(interface_identifier);
              unpackedDimension = Unpacked_dimension;
            }
            Signal* signal =
                new Signal(fC, identifier, interfIdName, VObjectType::slNoType,
                           unpackedDimension, false);
            signal->setStatic();
            component->getSignals().push_back(signal);
            interface_identifier = fC->Sibling(interface_identifier);
            while (interface_identifier &&
                   (fC->Type(interface_identifier) ==
                    VObjectType::paUnpacked_dimension)) {
              interface_identifier = fC->Sibling(interface_identifier);
            }
          }
          break;
        }
        case VObjectType::paAttribute_instance:
          /* module dff0_test(n1);
              (* init = 32'd1 *)
              output n1; */
          subNode = fC->Sibling(subNode);
          subType = fC->Type(subNode);
          [[fallthrough]];
        case VObjectType::paInput_declaration:
        case VObjectType::paOutput_declaration:
        case VObjectType::paInout_declaration: {
          /*
            n<> u<24> t<Data_type_or_implicit> p<25> l<7>
            n<> u<25> t<Net_port_type> p<28> c<24> s<27> l<7>
            n<c0> u<26> t<StringConst> p<27> l<7>
            n<> u<27> t<List_of_port_identifiers> p<28> c<26> l<7>
            n<> u<28> t<Output_declaration> p<29> c<25> l<7>
           */
          NodeId net_port_type = fC->Child(subNode);
          NodeId Packed_dimension;
          bool is_signed = false;
          bool is_var = false;
          NodeId nodeType;
          VObjectType signal_type = getSignalType(
              fC, net_port_type, /*ref*/ Packed_dimension,
              /*ref*/ is_signed, /*ref*/ is_var, /*ref*/ nodeType);
          NodeId list_of_port_identifiers = fC->Sibling(net_port_type);
          if (fC->Type(list_of_port_identifiers) ==
              VObjectType::paPacked_dimension) {
            list_of_port_identifiers = fC->Sibling(list_of_port_identifiers);
          }
          NodeId signal = fC->Child(list_of_port_identifiers);
          if (!nodeType) {
            nodeType = fC->Child(net_port_type);
          }
          setDirectionAndType(component, fC, signal, subType, signal_type,
                              Packed_dimension, is_signed, is_var, nodeType,
                              attributes);
          break;
        }
        default:
          break;
      }
      break;
    }
    default:
      break;
  }
  return true;
}

bool CompileHelper::compileAnsiPortDeclaration(
    DesignComponent* component, const FileContent* fC, NodeId id,
    VObjectType& port_direction, UHDM::VectorOfattribute* attributes) {
  // An attribute instance written on an ANSI port, `(* keep *) input a`,
  // is a SIBLING before this node and is compiled by the caller: stamp it on
  // every port and signal this declaration creates, as the non-ANSI path
  // does.
  const size_t nb_ports = component->getPorts().size();
  const size_t nb_signals = component->getSignals().size();
  /*
  n<mem_if> u<3> t<StringConst> p<4> l<11>
  n<> u<4> t<Data_type> p<5> c<3> l<11>
  n<> u<5> t<Data_type_or_implicit> p<6> c<4> l<11>
  n<> u<6> t<Net_port_type> p<7> c<5> l<11>
  n<> u<7> t<Net_port_header> p<9> c<6> s<8> l<11>
  n<sif1> u<8> t<StringConst> p<9> l<11>
  n<> u<9> t<Ansi_port_declaration> p<16> c<7> s<15> l<11>

  or

  n<> u<3> t<PortDir_Inp> p<7> s<6> l<1>
  n<> u<4> t<NetType_Wire> p<6> s<5> l<1>
  n<> u<5> t<Data_type_or_implicit> p<6> l<1>
  n<> u<6> t<Net_port_type> p<7> c<4> l<1>
  n<> u<7> t<Net_port_header> p<9> c<3> s<8> l<1>
  */

  NodeId net_port_header = fC->Child(id);
  NodeId identifier = fC->Sibling(net_port_header);
  NodeId net_port_type = fC->Child(net_port_header);
  VObjectType dir_type = fC->Type(net_port_type);
  const bool has_dir = (dir_type == VObjectType::paPortDir_Out ||
                        dir_type == VObjectType::paPortDir_Inp ||
                        dir_type == VObjectType::paPortDir_Inout ||
                        dir_type == VObjectType::paPortDir_Ref);
  // A port of a GROUPED ANSI list -- the direction keyword written once for
  // several typed declarations:
  //
  //     input
  //         logic [3:0] a,
  //         logic [3:0] b,     // no PortDir node of its own
  //         logic [N-1:0] c,
  //
  // reaches this function without a PortDir child.  Only `a` went through the
  // directed path below; `b` and `c` fell into the last branch, which was
  // written for interface ports and creates a Signal with NO packed dimension
  // and no entry in the component's signals -- so they elaborated as 1-bit
  // nets with no typespec at all (RSD's CircularRangePicker: `request` 1 bit
  // instead of 16, `tailPtr` 1 instead of 4, in 12 of its modules).  A
  // declaration that carries its own vector data type is handled exactly like
  // the directed one, with the direction inherited from the group.
  bool typed_no_dir = false;
  if (!has_dir &&
      fC->Type(net_port_header) != VObjectType::paInterface_port_header) {
    NodeId dtoi = fC->Child(net_port_type);
    const VObjectType dtoiType = fC->Type(dtoi);
    if (dtoiType == VObjectType::paData_type_or_implicit) {
      NodeId dt = fC->Child(dtoi);
      const VObjectType dtType = fC->Type(dt);
      if (dtType == VObjectType::paData_type) {
        VObjectType t = fC->Type(fC->Child(dt));
        typed_no_dir = (t == VObjectType::paIntVec_TypeReg ||
                        t == VObjectType::paIntVec_TypeLogic ||
                        t == VObjectType::paIntVec_TypeBit ||
                        // `integer y` / `int y` (LRM 23.2.2.3 example mh19)
                        t == VObjectType::paIntegerAtomType_Integer ||
                        t == VObjectType::paIntegerAtomType_Int ||
                        t == VObjectType::paIntegerAtomType_Shortint ||
                        t == VObjectType::paIntegerAtomType_LongInt ||
                        t == VObjectType::paIntegerAtomType_Byte ||
                        t == VObjectType::paIntegerAtomType_Time);
      } else if (dtType == VObjectType::paPacked_dimension ||
                 dtType == VObjectType::paSigning_Signed ||
                 dtType == VObjectType::paSigning_Unsigned) {
        // Implicit type with a range: `module mh16([5:0] x, ...)` (LRM
        // 23.2.2.3 example) -- an inout logic port, not an interface.
        typed_no_dir = true;
      }
    } else if (dtoiType == VObjectType::paNetType_Wire ||
               dtoiType == VObjectType::paNetType_Tri ||
               dtoiType == VObjectType::paNetType_Wand ||
               dtoiType == VObjectType::paNetType_Wor ||
               dtoiType == VObjectType::paNetType_Uwire) {
      // `wire y` after a direction-less port (example mh16).
      typed_no_dir = true;
    }
  }
  if (has_dir || typed_no_dir) {
    if (has_dir) {
      port_direction = dir_type;
      net_port_type = fC->Sibling(net_port_type);
    }
    NodeId NetType = fC->Child(net_port_type);
    if (fC->Type(NetType) == VObjectType::paData_type_or_implicit) {
      NodeId Data_type = fC->Child(NetType);
      if (fC->Type(Data_type) == VObjectType::paData_type) {
        NetType = fC->Child(Data_type);
      }
    }

    NodeId packedDimension = fC->Sibling(NetType);
    if (fC->Type(packedDimension) ==
        VObjectType::slStringConst) {  // net type is class_scope
      packedDimension = fC->Sibling(packedDimension);
    }
    if (fC->Type(NetType) == VObjectType::paImplicit_data_type) {
      packedDimension = fC->Child(NetType);
      if (fC->Type(packedDimension) != VObjectType::paPacked_dimension) {
        packedDimension = InvalidNodeId;
      }
    }
    NodeId specParamId;
    bool is_signed = false;
    bool is_var = false;
    if (!packedDimension) {
      packedDimension = fC->Child(NetType);
    }

    if (fC->Type(packedDimension) == VObjectType::paSigning_Signed) {
      packedDimension = fC->Sibling(packedDimension);
    } else if (fC->Type(packedDimension) == VObjectType::paSigning_Unsigned) {
      packedDimension = fC->Sibling(packedDimension);
    }
    if (fC->Type(NetType) == VObjectType::paClass_scope) {
      specParamId = NetType;
    } else if (fC->Type(NetType) == VObjectType::slStringConst) {
      specParamId = NetType;
    }
    if (fC->Type(packedDimension) != VObjectType::paPacked_dimension) {
      packedDimension = InvalidNodeId;
    }

    NodeId nodeType;
    VObjectType signal_type =
        getSignalType(fC, net_port_type, /*ref*/ packedDimension,
                      /*ref*/ is_signed, /*ref*/ is_var, /*ref*/ nodeType);
    NodeId unpackedDimension;
    NodeId defaultValue;
    NodeId tmp = fC->Sibling(identifier);
    if (fC->Type(tmp) == VObjectType::paUnpacked_dimension) {
      unpackedDimension = tmp;
    } else if (fC->Type(tmp) == VObjectType::paVariable_dimension) {
      // A `var` port (`output var logic [W-1:0] o [N-1:0]`) is parsed through
      // variable_port_header, whose dimension is a Variable_dimension wrapping
      // the Unpacked_dimension; only the bare form was captured, so the port
      // lost its unpacked dimension and elaborated as a scalar logic_var.
      NodeId inner = fC->Child(tmp);
      if (fC->Type(inner) == VObjectType::paUnpacked_dimension) {
        unpackedDimension = inner;
      }
      tmp = fC->Sibling(tmp);
    }
    if (fC->Type(tmp) == VObjectType::paConstant_expression) {
      defaultValue = tmp;
      if (dir_type == VObjectType::paPortDir_Ref) {
        Location loc(fC->getFileId(tmp), fC->Line(tmp), fC->Column(tmp),
                     m_symbols->registerSymbol(fC->SymName(identifier)));
        Error err(ErrorDefinition::COMP_ILLEGAL_DEFAULT_PORT_VALUE, loc, loc);
        m_errors->addError(err);
      }
    }
    if (!nodeType) {
      nodeType = NetType;
    }
    Signal* p = new Signal(fC, identifier, signal_type, packedDimension,
                           port_direction, specParamId ? specParamId : nodeType,
                           unpackedDimension, is_signed);
    if (is_var) p->setVar();
    p->setDefaultValue(defaultValue);
    p->setStatic();
    component->getPorts().push_back(p);
    Signal* s = new Signal(fC, identifier, signal_type, packedDimension,
                           port_direction, specParamId ? specParamId : nodeType,
                           unpackedDimension, is_signed);
    if (is_var) s->setVar();
    s->setStatic();
    component->getSignals().push_back(s);
  } else if (dir_type == VObjectType::paInterface_identifier) {
    NodeId interface_port_header = net_port_header;
    NodeId interface_identifier = fC->Child(interface_port_header);
    NodeId interface_name = fC->Child(interface_identifier);
    NodeId port_name = fC->Sibling(interface_port_header);
    NodeId unpacked_dimension = fC->Sibling(port_name);
    /*
    n<mem_if> u<10> t<StringConst> p<12> s<11> l<11>
    n<system> u<11> t<StringConst> p<12> l<11>
    n<> u<12> t<Interface_identifier> p<13> c<10> l<11>
    n<> u<13> t<Interface_port_header> p<15> c<12> s<14> l<11>
    n<sif2> u<14> t<StringConst> p<15> l<11>
    n<> u<15> t<Ansi_port_declaration> p<16> c<13> l<11>
    */
    Signal* s = new Signal(fC, port_name, interface_name, VObjectType::slNoType,
                           unpacked_dimension, false);
    s->setStatic();
    s->setTypespecId(interface_name);
    component->getPorts().push_back(s);
  } else {
    NodeId data_type_or_implicit = fC->Child(net_port_type);
    NodeId data_type = fC->Child(data_type_or_implicit);
    if (data_type) {
      NodeId if_type_name_s = fC->Child(data_type);
      NodeId unpackedDimension = fC->Sibling(identifier);
      if (fC->Type(unpackedDimension) != VObjectType::paUnpacked_dimension)
        unpackedDimension = InvalidNodeId;
      // A module port with a vector data type and no direction keyword of its
      // own is a grouped ANSI declaration and took the directed path above;
      // what reaches here is an interface port header.
      if (fC->Type(if_type_name_s) == VObjectType::paIntVec_TypeReg ||
          fC->Type(if_type_name_s) == VObjectType::paIntVec_TypeLogic) {
        Signal* signal =
            new Signal(fC, identifier, fC->Type(if_type_name_s),
                       VObjectType::slNoType, unpackedDimension, false);
        signal->setStatic();
        component->getPorts().push_back(signal);
        // DO NOT create signals for interfaces:
        // component->getSignals().push_back(signal);
      } else {
        Signal* s = new Signal(fC, identifier, if_type_name_s,
                               VObjectType::slNoType, unpackedDimension, false);
        s->setStatic();
        s->setTypespecId(if_type_name_s);
        // The name is either an interface or a TYPEDEF -- which one is only
        // known at elaboration (bindPortType_).  A typedef under a grouped
        // direction keyword may carry a packed dimension of its own
        // (`RISCV_ISF_Common [DECODE_WIDTH-1:0] isf,` in RSD's
        // DecodedBranchResolver); dropping it here elaborated the port as
        // ONE element (32 bits instead of 64).  Keep it on the port; an
        // interface never has one.
        NodeId typedefPacked = fC->Sibling(if_type_name_s);
        if (fC->Type(typedefPacked) == VObjectType::paPacked_dimension)
          s->setPackedDimension(typedefPacked);
        component->getPorts().push_back(s);
        // DO NOT create signals for interfaces:
        // component->getSignals().push_back(signal);
      }
    } else {
      VObjectType dataType = VObjectType::paData_type_or_implicit;
      NodeId packed;
      NodeId unpacked;
      bool is_signed = false;
      NodeId specParamId;
      // Reuse last signal data type (if any)
      Signal* last = nullptr;
      if (!component->getPorts().empty()) {
        last = component->getPorts().back();
        dataType = last->getType();
        packed = last->getPackedDimension();
        is_signed = last->isSigned();
        specParamId = last->getTypeSpecId();
        unpacked = last->getUnpackedDimension();
      }
      // `output reg [31:0] x = 1, y = 2`: the continuation port `y` carries
      // its own `= 2` after the identifier (and any unpacked dimension).  It
      // was never recorded, so the definition's `y` lost its initializer
      // while `x` kept it (Icarus ivtest module_output_port_list_def).
      NodeId contDefault;
      for (NodeId t = fC->Sibling(identifier); t; t = fC->Sibling(t)) {
        if (fC->Type(t) == VObjectType::paConstant_expression) {
          contDefault = t;
          break;
        }
        if (fC->Type(t) != VObjectType::paUnpacked_dimension &&
            fC->Type(t) != VObjectType::paVariable_dimension)
          break;
      }
      if (specParamId) {
        Signal* signal =
            new Signal(fC, identifier, dataType, packed, port_direction,
                       specParamId, unpacked, is_signed);
        signal->setStatic();
        signal->setDefaultValue(contDefault);
        component->getPorts().push_back(signal);
        signal = new Signal(fC, identifier, dataType, packed, port_direction,
                            specParamId, unpacked, is_signed);
        signal->setStatic();
        component->getSignals().push_back(signal);
      } else {
        if (fC->Type(net_port_header) == VObjectType::paInterface_port_header) {
          dataType = VObjectType::paInterface_port_header;
        }
        Signal* signal = new Signal(fC, identifier, dataType, port_direction,
                                    packed, is_signed);
        if (fC->Type(net_port_header) == VObjectType::paInterface_port_header) {
          signal->setTypespecId(identifier);
        }
        signal->setStatic();
        signal->setDefaultValue(contDefault);
        component->getPorts().push_back(signal);
        signal = new Signal(fC, identifier, dataType, port_direction, packed,
                            is_signed);
        if (fC->Type(net_port_header) == VObjectType::paInterface_port_header) {
          signal->setTypespecId(identifier);
        }
        signal->setStatic();
        component->getSignals().push_back(signal);
      }
    }
  }
  if (attributes) {
    for (size_t i = nb_ports; i < component->getPorts().size(); i++)
      component->getPorts()[i]->attributes(attributes);
    for (size_t i = nb_signals; i < component->getSignals().size(); i++)
      component->getSignals()[i]->attributes(attributes);
  }
  return true;
}

bool CompileHelper::compileNetDeclaration(DesignComponent* component,
                                          const FileContent* fC, NodeId id,
                                          bool interface,
                                          CompileDesign* compileDesign,
                                          UHDM::VectorOfattribute* attributes) {
  /*
 n<> u<17> t<NetType_Wire> p<18> l<27>
 n<> u<18> t<NetTypeOrTrireg_Net> p<22> c<17> s<21> l<27>
 n<a> u<19> t<StringConst> p<20> l<27>
 n<> u<20> t<Net_decl_assignment> p<21> c<19> l<27>
 n<> u<21> t<List_of_net_decl_assignments> p<22> c<20> l<27>
 n<> u<22> t<Net_declaration> p<23> c<18> l<27>
   */
  NodeId List_of_net_decl_assignments;
  NodeId Packed_dimension;
  bool isSigned = false;
  VObjectType nettype = VObjectType::slNoType;
  VObjectType subnettype = VObjectType::slNoType;
  NodeId strength;
  NodeId NetTypeOrTrireg_Net = fC->Child(id);
  NodeId NetType = fC->Child(NetTypeOrTrireg_Net);
  if (!NetType) {
    NetType = NetTypeOrTrireg_Net;
    nettype = fC->Type(NetType);
    if (NetType) {
      if (fC->SymName(NetType) == "logic") {
        nettype = VObjectType::paIntVec_TypeLogic;
      }
    }
    NodeId Data_type_or_implicit = fC->Sibling(NetType);
    // `net_type [drive_strength | charge_strength] ...` (LRM 6.7):
    // `wire (strong0, weak1) w = x;`, `trireg (small) t;`.  The strength
    // node precedes the data type; it was read as the data type and the
    // declaration was dropped (#4727).
    if (fC->Type(Data_type_or_implicit) == VObjectType::paDrive_strength ||
        fC->Type(Data_type_or_implicit) == VObjectType::paCharge_strength) {
      strength = Data_type_or_implicit;
      Data_type_or_implicit = fC->Sibling(Data_type_or_implicit);
    }
    Packed_dimension = fC->Child(Data_type_or_implicit);
    if (fC->Type(Packed_dimension) == VObjectType::paSigning_Signed) {
      isSigned = true;
    }
    if (fC->Type(Data_type_or_implicit) == VObjectType::paData_type_or_implicit)
      List_of_net_decl_assignments = fC->Sibling(Data_type_or_implicit);
    else
      List_of_net_decl_assignments = Data_type_or_implicit;
  } else {
    nettype = fC->Type(NetType);
    NodeId net = fC->Sibling(NetTypeOrTrireg_Net);
    if (fC->Type(net) == VObjectType::paPacked_dimension) {
      List_of_net_decl_assignments = fC->Sibling(net);
    } else {
      List_of_net_decl_assignments = net;
    }
  }

  NodeId delay;
  if (fC->Type(List_of_net_decl_assignments) == VObjectType::paDelay3 ||
      fC->Type(List_of_net_decl_assignments) == VObjectType::paDelay_control) {
    delay = List_of_net_decl_assignments;
    List_of_net_decl_assignments = fC->Sibling(List_of_net_decl_assignments);
  }
  NodeId net_decl_assignment = fC->Child(List_of_net_decl_assignments);
  if (!net_decl_assignment) {
    net_decl_assignment = List_of_net_decl_assignments;
  }
  while (net_decl_assignment) {
    NodeId signal = fC->Child(net_decl_assignment);
    if (!signal) {
      signal = net_decl_assignment;
    }
    Signal* portRef = nullptr;
    for (auto& port : component->getPorts()) {
      if (port->getName() == fC->SymName(signal)) {
        port->setType(fC->Type(NetType));
        portRef = port;
        break;
      }
    }
    NodeId Unpacked_dimension;
    NodeId tmp = fC->Sibling(signal);
    if (fC->Type(tmp) == VObjectType::paUnpacked_dimension) {
      Unpacked_dimension = tmp;
    }

    if (fC->Type(Packed_dimension) == VObjectType::paData_type) {
      NetType = fC->Child(Packed_dimension);
      if (fC->Type(NetType) !=
          VObjectType::paIntVec_TypeLogic) {  //"wire logic" is "wire"
        subnettype = nettype;
        nettype = fC->Type(NetType);
      }
    }

    if (nettype == VObjectType::slStringConst) {
      Signal* sig = new Signal(fC, signal, InvalidNodeId, subnettype,
                               Unpacked_dimension, false);
      if (portRef) portRef->setLowConn(sig);
      sig->setDelay(delay);
      sig->setDriveStrength(strength);
      sig->setStatic();
      sig->setTypespecId(NetType);
      sig->attributes(attributes);
      if (isSigned) sig->setSigned();
      // Preserve the original net keyword (e.g. wand/wor) for typed net decls
      // like "wand typename". ElaborationStep may later overwrite m_type.
      if (subnettype != VObjectType::slNoType) sig->setSubNetType(subnettype);
      component->getSignals().push_back(sig);
    } else {
      Signal* sig =
          new Signal(fC, signal, nettype, Packed_dimension,
                     VObjectType::slNoType, NetType, Unpacked_dimension, false);
      if (portRef) portRef->setLowConn(sig);
      sig->setDelay(delay);
      sig->setDriveStrength(strength);
      sig->setStatic();
      sig->attributes(attributes);
      if (isSigned) sig->setSigned();
      // Preserve the original net keyword (e.g. wand/wor) for typed net decls
      // like "wand integer" where nettype was overwritten by the data type.
      if (subnettype != VObjectType::slNoType) sig->setSubNetType(subnettype);
      component->getSignals().push_back(sig);
    }

    net_decl_assignment = fC->Sibling(net_decl_assignment);
  }
  return true;
}

void CompileHelper::compileImportDeclaration(DesignComponent* component,
                                             const FileContent* fC,
                                             NodeId package_import_item_id,
                                             CompileDesign* compileDesign) {
  /*
     Verilog:
       import my_pkg::opcode_e, my_pkg::OPCODE_LOAD;
     Expected tree:
       n<my_pkg> u<27> t<StringConst> p<29> s<28> l<3>
       n<opcode_e> u<28> t<StringConst> p<29> l<3>
       n<> u<29> t<Package_import_item> p<33> c<27> s<32> l<3>
       n<my_pkg> u<30> t<StringConst> p<32> s<31> l<3>
       n<OPCODE_LOAD> u<31> t<StringConst> p<32> l<3>
       n<> u<32> t<Package_import_item> p<33> c<30> l<3>
       n<> u<33> t<Package_import_declaration> p<34> c<29> l<3>
     */
  Serializer& s = compileDesign->getSerializer();
  while (package_import_item_id) {
    import_typespec* import_stmt = s.MakeImport_typespec();
    fC->populateCoreMembers(package_import_item_id, package_import_item_id,
                            import_stmt);
    import_stmt->VpiName(fC->SymName(package_import_item_id));
    NodeId package_name_id = fC->Child(package_import_item_id);

    NodeId item_name_id = fC->Sibling(package_name_id);
    Value* item_name = m_exprBuilder.getValueFactory().newStValue();
    if (item_name_id) {
      item_name->set(fC->SymName(item_name_id));
    } else {
      item_name->set("*");
    }
    UHDM::constant* imported_item = constantFromValue(item_name, compileDesign);
    if (item_name_id) {
      // In case of "*" item_name_id will be 0
      fC->populateCoreMembers(item_name_id, item_name_id, imported_item);
    }
    m_exprBuilder.deleteValue(item_name);
    import_stmt->Item(imported_item);

    const std::string_view package_name = fC->SymName(package_name_id);
    import_stmt->VpiName(package_name);

    package_import_item_id = fC->Sibling(package_import_item_id);
    component->addImportedSymbol(import_stmt);
  }
}

bool CompileHelper::compileDataDeclaration(
    DesignComponent* component, const FileContent* fC, NodeId id,
    bool interface, CompileDesign* compileDesign, Reduce reduce,
    UHDM::VectorOfattribute* attributes) {
  NodeId subNode = fC->Child(id);
  VObjectType subType = fC->Type(subNode);
  switch (subType) {
    case VObjectType::paPackage_import_declaration:
      break;
    case VObjectType::paType_declaration:
    case VObjectType::paNet_type_declaration: {
      /*
        n<> u<15> t<Data_type> p<17> c<8> s<16> l<13>
        n<fsm_t> u<16> t<StringConst> p<17> l<13>
        n<> u<17> t<Type_declaration> p<18> c<15> l<13>
        n<> u<18> t<Data_declaration> p<19> c<17> l<13>
       */
      compileTypeDef(component, fC, id, compileDesign, reduce, nullptr);
      break;
    }
    default:
      /*
       n<> u<29> t<IntVec_TypeReg> p<30> l<29>
       n<> u<30> t<Data_type> p<34> c<29> s<33> l<29>
       n<b> u<31> t<StringConst> p<32> l<29>
       n<> u<32> t<Variable_decl_assignment> p<33> c<31> l<29>
       n<> u<33> t<List_of_variable_decl_assignments> p<34> c<32> l<29>
       n<> u<34> t<Variable_declaration> p<35> c<30> l<29>
       n<> u<35> t<Data_declaration> p<36> c<34> l<29>
       */
      NodeId data_decl = id;
      NodeId var_decl = fC->Child(data_decl);
      VObjectType type = fC->Type(data_decl);
      // Module, program and compilation-unit ($unit) variables are static
      // (LRM 6.21).
      bool is_static = (valuedcomponenti_cast<ModuleDefinition*>(component) ||
                        valuedcomponenti_cast<Program*>(component) ||
                        valuedcomponenti_cast<FileContent*>(component));
      if (fC->Type(var_decl) == VObjectType::paLifetime_Automatic) {
        is_static = false;
        data_decl = fC->Sibling(var_decl);
        var_decl = data_decl;
      } else if (type == VObjectType::paData_declaration) {
        data_decl = fC->Child(data_decl);
        type = fC->Type(data_decl);
        var_decl = data_decl;
      }
      bool is_local = false;
      bool is_protected = false;
      bool is_rand = false;
      bool is_randc = false;
      bool is_const = false;
      bool is_signed = false;
      while ((type == VObjectType::paPropQualifier_ClassItem) ||
             (type == VObjectType::paPropQualifier_Rand) ||
             (type == VObjectType::paPropQualifier_Randc) ||
             (type == VObjectType::paConst_type) ||
             (type == VObjectType::paLifetime_Static)) {
        NodeId qualifier = fC->Child(data_decl);
        VObjectType qualType = fC->Type(qualifier);
        if (qualType == VObjectType::paClassItemQualifier_Protected)
          is_protected = true;
        if (qualType == VObjectType::paClassItemQualifier_Static)
          is_static = true;
        if (qualType == VObjectType::paClassItemQualifier_Local)
          is_local = true;
        if (type == VObjectType::paPropQualifier_Rand) is_rand = true;
        if (type == VObjectType::paPropQualifier_Randc) is_randc = true;
        if (type == VObjectType::paConst_type) is_const = true;
        if (type == VObjectType::paLifetime_Static) is_static = true;
        data_decl = fC->Sibling(data_decl);
        type = fC->Type(data_decl);
        var_decl = data_decl;
      }

      NodeId variable_declaration = var_decl;
      if (fC->Type(variable_declaration) == VObjectType::paData_declaration)
        variable_declaration = fC->Child(variable_declaration);
      bool var_type = false;
      if (fC->Type(variable_declaration) == VObjectType::paConst_type) {
        variable_declaration = fC->Sibling(variable_declaration);
        is_const = true;
      }
      if (fC->Type(variable_declaration) == VObjectType::paVar_type) {
        variable_declaration = fC->Sibling(variable_declaration);
        var_type = true;
      }
      NodeId data_type = fC->Child(variable_declaration);
      NodeId intVec_TypeReg = fC->Child(data_type);
      if (fC->Type(intVec_TypeReg) == VObjectType::paVIRTUAL)
        intVec_TypeReg = fC->Sibling(intVec_TypeReg);
      if (fC->Type(intVec_TypeReg) == VObjectType::paIntegerAtomType_Byte ||
          fC->Type(intVec_TypeReg) == VObjectType::paIntegerAtomType_Int ||
          fC->Type(intVec_TypeReg) == VObjectType::paIntegerAtomType_Integer ||
          fC->Type(intVec_TypeReg) == VObjectType::paIntegerAtomType_LongInt ||
          fC->Type(intVec_TypeReg) == VObjectType::paIntegerAtomType_Shortint ||
          fC->Type(intVec_TypeReg) == VObjectType::paReal_number) {
        is_signed = true;
      }
      NodeId packedDimension = fC->Sibling(intVec_TypeReg);
      if (fC->Type(packedDimension) == VObjectType::slStringConst) {
        // class or package name;
        if (fC->Type(fC->Sibling(packedDimension)) ==
            VObjectType::paPacked_dimension) {
          packedDimension = fC->Sibling(packedDimension);
        } else {
          packedDimension = InvalidNodeId;
        }
      } else if (fC->Type(packedDimension) == VObjectType::paSigning_Signed) {
        is_signed = true;
        packedDimension = fC->Sibling(packedDimension);
      } else if (fC->Type(packedDimension) == VObjectType::paSigning_Unsigned) {
        packedDimension = fC->Sibling(packedDimension);
        is_signed = false;
      }
      NodeId unpackedDimension;
      NodeId list_of_variable_decl_assignments = fC->Sibling(data_type);
      if (fC->Type(list_of_variable_decl_assignments) ==
          VObjectType::paPacked_dimension) {
        list_of_variable_decl_assignments =
            fC->Sibling(list_of_variable_decl_assignments);
      }
      NodeId variable_decl_assignment =
          fC->Child(list_of_variable_decl_assignments);
      while (variable_decl_assignment) {
        NodeId signal = fC->Child(variable_decl_assignment);
        Signal* portRef = nullptr;
        unpackedDimension = fC->Sibling(signal);
        for (Signal* port : component->getPorts()) {
          if (port->getName() == fC->SymName(signal)) {
            port->setType(fC->Type(intVec_TypeReg));
            portRef = port;
            break;
          }
        }
        Signal* sig = nullptr;
        VObjectType sigType = fC->Type(intVec_TypeReg);

        sig = new Signal(fC, signal, sigType, packedDimension,
                         VObjectType::slNoType, intVec_TypeReg,
                         unpackedDimension, false);

        if (is_const) sig->setConst();
        if (var_type) sig->setVar();
        if (portRef) portRef->setLowConn(sig);
        if (is_local) sig->setLocal();
        if (is_static) sig->setStatic();
        if (is_protected) sig->setProtected();
        if (is_rand) sig->setRand();
        if (is_randc) sig->setRandc();
        if (is_signed) sig->setSigned();
        sig->attributes(attributes);
        component->getSignals().push_back(sig);
        variable_decl_assignment = fC->Sibling(variable_decl_assignment);
      }
      break;
  }
  return true;
}

void CompileHelper::setDriveStrength(const FileContent* fC,
                                     NodeId Drive_strength,
                                     UHDM::cont_assign* cassign) {
  if (!Drive_strength) return;
  // `(strength0, strength1)` in either order: each strength sets the
  // property of its own value.
  for (NodeId strength = fC->Child(Drive_strength); strength;
       strength = fC->Sibling(strength)) {
    const VObjectType st = fC->Type(strength);
    if (st == VObjectType::paSUPPLY0 || st == VObjectType::paSTRONG0 ||
        st == VObjectType::paPULL0 || st == VObjectType::paWEAK0 ||
        st == VObjectType::paHIGHZ0) {
      cassign->VpiStrength0(UhdmWriter::getStrengthType(st));
    } else {
      cassign->VpiStrength1(UhdmWriter::getStrengthType(st));
    }
  }
}

std::vector<cont_assign*> CompileHelper::compileContinuousAssignment(
    DesignComponent* component, const FileContent* fC,
    NodeId List_of_net_assignments, CompileDesign* compileDesign,
    ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  std::vector<cont_assign*> assigns;
  /*
n<o> u<6> t<StringConst> p<7> l<4>
n<> u<7> t<Ps_or_hierarchical_identifier> p<10> c<6> s<9> l<4>
n<> u<8> t<Constant_bit_select> p<9> l<4>
n<> u<9> t<Constant_select> p<10> c<8> l<4>
n<> u<10> t<Net_lvalue> p<15> c<7> s<14> l<4>
n<i> u<11> t<StringConst> p<12> l<4>
n<> u<12> t<Primary_literal> p<13> c<11> l<4>
n<> u<13> t<Primary> p<14> c<12> l<4>
n<> u<14> t<Expression> p<15> c<13> l<4>
n<> u<15> t<Net_assignment> p<16> c<10> l<4>
n<> u<16> t<List_of_net_assignments> p<17> c<15> l<4>
n<> u<17> t<Continuous_assign> p<18> c<16> l<4>
*/
  NodeId Drive_strength;
  expr* delay_expr = nullptr;
  // NodeId List_of_net_assignments = fC->Child(id);
  if (fC->Type(List_of_net_assignments) == VObjectType::paDrive_strength) {
    Drive_strength = List_of_net_assignments;
    List_of_net_assignments = fC->Sibling(List_of_net_assignments);
  }
  // `assign [drive_strength] [delay3] list_of_net_assignments`: the delay
  // may follow the strength (`assign (strong0, weak1) #2 z = x;`).
  if (fC->Type(List_of_net_assignments) == VObjectType::paDelay3) {
    delay_expr =
        (expr*)compileExpression(component, fC, List_of_net_assignments,
                                 compileDesign, Reduce::No, nullptr, instance);
    List_of_net_assignments = fC->Sibling(List_of_net_assignments);
  }
  NodeId Net_assignment = fC->Child(List_of_net_assignments);
  while (Net_assignment) {
    NodeId Net_lvalue = fC->Child(Net_assignment);
    NodeId Expression = fC->Sibling(Net_lvalue);
    if (Expression &&
        (fC->Type(Expression) != VObjectType::paUnpacked_dimension)) {
      // LHS
      NodeId Ps_or_hierarchical_identifier = fC->Child(Net_lvalue);
      NodeId Hierarchical_identifier = Ps_or_hierarchical_identifier;
      if (fC->Type(fC->Child(Ps_or_hierarchical_identifier)) ==
          VObjectType::paHierarchical_identifier) {
        Hierarchical_identifier = fC->Child(fC->Child(Hierarchical_identifier));
      }
      UHDM::any* lhs_exp =
          compileExpression(component, fC, Hierarchical_identifier,
                            compileDesign, Reduce::No, nullptr, instance);
      NodeId Constant_select = fC->Sibling(Ps_or_hierarchical_identifier);
      if ((fC->Type(Constant_select) == VObjectType::paConstant_select) &&
          (Ps_or_hierarchical_identifier != Hierarchical_identifier) &&
          (lhs_exp->UhdmType() == uhdmhier_path)) {
        if (UHDM::any* sel = compileSelectExpression(
                component, fC, fC->Child(Constant_select), "", compileDesign,
                Reduce::No, lhs_exp, instance, false)) {
          hier_path* path = (hier_path*)lhs_exp;
          any* last = path->Path_elems()->back();
          if (last->UhdmType() == uhdmref_obj &&
              sel->UhdmType() == uhdmbit_select) {
            ref_obj* last_ro = (ref_obj*)last;
            bit_select* sel_bs = (bit_select*)sel;
            path->Path_elems()->pop_back();
            sel_bs->VpiName(last->VpiName());
            sel_bs->VpiFullName(
                StrCat(last_ro->VpiFullName(), decompileHelper(sel)));
          }
          path->Path_elems()->push_back(sel);
          std::string path_name(path->VpiName());
          path_name += decompileHelper(sel);
          path->VpiName(path_name);
          path->VpiFullName(path_name);
        }
      }

      UHDM::cont_assign* cassign = s.MakeCont_assign();

      // RHS
      UHDM::any* rhs_exp =
          compileExpression(component, fC, Expression, compileDesign,
                            Reduce::No, cassign, instance);

      setDriveStrength(fC, Drive_strength, cassign);
      if (delay_expr != nullptr) {
        delay_expr->VpiParent(cassign);
        cassign->Delay(delay_expr);
      }

      cassign->Lhs((UHDM::expr*)lhs_exp);
      cassign->Rhs((UHDM::expr*)rhs_exp);
      setParentNoOverride(lhs_exp, cassign);
      setParentNoOverride(rhs_exp, cassign);
      fC->populateCoreMembers(List_of_net_assignments, List_of_net_assignments,
                              cassign);
      assigns.push_back(cassign);
    }
    Net_assignment = fC->Sibling(Net_assignment);
  }
  return assigns;
}

std::string CompileHelper::decompileHelper(const any* sel) {
  std::string path_name;
  UHDM::ExprEval eval;
  if (sel == nullptr) {
    return "";
  }
  if (sel->UhdmType() == uhdmconstant) {
    const std::string_view ind = ((expr*)sel)->VpiDecompile();
    path_name.append(ind);
  } else if (sel->UhdmType() == uhdmref_obj) {
    const std::string_view ind = ((expr*)sel)->VpiName();
    path_name.append(ind);
  } else if (sel->UhdmType() == uhdmoperation) {
    path_name.append(eval.prettyPrint(sel));
  } else if (sel->UhdmType() == uhdmbit_select) {
    bit_select* bsel = (bit_select*)sel;
    const expr* index = bsel->VpiIndex();
    if (index->UhdmType() == uhdmconstant) {
      const std::string_view ind = ((expr*)index)->VpiDecompile();
      path_name.append("[").append(ind).append("]");
    } else if (index->UhdmType() == uhdmref_obj) {
      const std::string_view ind = ((expr*)index)->VpiName();
      path_name.append("[").append(ind).append("]");
    } else if (index->UhdmType() == uhdmoperation) {
      path_name.append("[" + eval.prettyPrint(index) + "]");
    }
  } else if (const part_select* pselect = any_cast<const part_select*>(sel)) {
    std::string selectRange =
        StrCat("[", decompileHelper(pselect->Left_range()), ":",
               decompileHelper(pselect->Right_range()), "]");
    path_name += selectRange;
  } else if (const indexed_part_select* pselect =
                 any_cast<const indexed_part_select*>(sel)) {
    std::string selectRange = StrCat(
        "[", decompileHelper(pselect->Base_expr()),
        ((pselect->VpiIndexedPartSelectType() == vpiPosIndexed) ? "+" : "-"),
        ":", decompileHelper(pselect->Width_expr()), "]");
    path_name += selectRange;
  } else if (const var_select* pselect = any_cast<const var_select*>(sel)) {
    std::string selectRange;
    VectorOfexpr* exprs = pselect->Exprs();
    for (auto ex : *exprs) {
      std::string tmp = decompileHelper(ex);
      if ((!tmp.empty()) && tmp[0] != '[') selectRange += StrCat("[");
      selectRange += StrCat(tmp);
      if ((!tmp.empty()) && tmp[0] != '[') selectRange += StrCat("]");
    }
    path_name += selectRange;
  }
  return path_name;
}

std::pair<std::vector<UHDM::module_array*>, std::vector<UHDM::ref_module*>>
CompileHelper::compileInstantiation(ModuleDefinition* mod,
                                    const FileContent* fC,
                                    CompileDesign* compileDesign, NodeId id,
                                    ValuedComponentI* instance) {
  std::pair<std::vector<UHDM::module_array*>, std::vector<UHDM::ref_module*>>
      results;
  UHDM::Serializer& s = compileDesign->getSerializer();
  NodeId moduleName = fC->sl_collect(id, VObjectType::slStringConst);
  const std::string_view libName = fC->getLibrary()->getName();
  const std::string_view mname = fC->SymName(moduleName);
  std::string modName = StrCat(libName, "@", mname);

  // The parameter overrides as written (`#(.A(3), .T(logic [1:0]))`,
  // `#(4, bit)`, `#4`), one list for each instance of the statement.  A
  // positional one has no name here: UhdmWriter names it from the
  // definition's parameter order.
  NodeId pva;
  for (NodeId c = fC->Child(id); c; c = fC->Sibling(c)) {
    const VObjectType t = fC->Type(c);
    if (t == VObjectType::paParameter_value_assignment ||
        t == VObjectType::paDelay2 ||
        (t == VObjectType::slIntConst &&
         (!fC->SymName(c).empty() && fC->SymName(c).front() == '#'))) {
      pva = c;
      break;
    }
    if (t == VObjectType::paHierarchical_instance) break;
  }
  auto paramOverrides = [&](UHDM::any* parent) -> UHDM::VectorOfparam_assign* {
    if (!pva) return nullptr;
    UHDM::VectorOfparam_assign* pas = s.MakeParam_assignVec();
    auto add = [&](std::string_view name, NodeId value, NodeId loc) {
      UHDM::param_assign* pa = s.MakeParam_assign();
      fC->populateCoreMembers(loc, loc, pa);
      pa->VpiParent(parent);
      pa->VpiOverriden(true);
      pa->VpiConnByName(!name.empty());
      UHDM::parameter* p = s.MakeParameter();
      p->VpiName(name);
      fC->populateCoreMembers(loc, loc, p);
      p->VpiParent(pa);
      pa->Lhs(p);
      UHDM::any* rhs = nullptr;
      if (value && fC->Type(value) == VObjectType::paParam_expression &&
          fC->Type(fC->Child(value)) == VObjectType::paData_type) {
        rhs = compileTypespec(mod, fC, fC->Child(value), compileDesign,
                              Reduce::No, pa, nullptr, false);
      } else if (value) {
        checkForLoops(true);
        rhs = compileExpression(mod, fC, value, compileDesign, Reduce::No, pa,
                                nullptr, true);
        checkForLoops(false);
      }
      if (rhs != nullptr) {
        rhs->VpiParent(pa);
        pa->Rhs(rhs);
      }
      pas->push_back(pa);
    };
    if (fC->Type(pva) == VObjectType::slIntConst) {
      // `m #4 u (...)`: one positional value, the digits after the `#`.
      UHDM::constant* c = s.MakeConstant();
      const std::string_view v = fC->SymName(pva).substr(1);
      c->VpiValue(StrCat("UINT:", v));
      c->VpiDecompile(v);
      c->VpiConstType(vpiUIntConst);
      c->VpiSize(64);
      fC->populateCoreMembers(pva, pva, c);
      add("", NodeId(), pva);
      c->VpiParent(pas->back());
      pas->back()->Rhs(c);
      return pas;
    }
    if (fC->Type(pva) == VObjectType::paDelay2) {
      // `m #(4, 5) u (a, b)` of a module the parser did not know yet: the
      // values parse as a delay's.
      NodeId v = fC->Child(pva);
      if (v && fC->Type(v) == VObjectType::paMintypmax_expression) {
        // The expression of a `min:typ:max` of one value.
        for (; v; v = fC->Sibling(v))
          add("", fC->Sibling(fC->Child(v)) ? v : fC->Child(v), v);
      } else if (v) {
        add("", v, pva);
      }
      if (pas->empty()) return nullptr;
      return pas;
    }
    NodeId list = fC->Child(pva);
    for (NodeId a = list ? fC->Child(list) : NodeId(); a; a = fC->Sibling(a)) {
      if (fC->Type(a) == VObjectType::paNamed_parameter_assignment) {
        NodeId formal = fC->Child(a);
        if (!formal) continue;
        add(fC->SymName(formal), fC->Sibling(formal), a);
      } else if (fC->Type(a) == VObjectType::paOrdered_parameter_assignment) {
        add("", fC->Child(a), a);
      }
    }
    if (pas->empty()) return nullptr;
    return pas;
  };

  NodeId typespecId = fC->Child(id);
  NodeId hierInstId = fC->sl_collect(id, VObjectType::paHierarchical_instance);
  while (hierInstId) {
    NodeId instId = fC->sl_collect(hierInstId, VObjectType::paName_of_instance);
    NodeId identifierId;
    std::string instName;
    if (instId) {
      identifierId = fC->Child(instId);
      instName = fC->SymName(identifierId);
    }

    NodeId unpackedDimId = fC->Sibling(identifierId);
    if (unpackedDimId) {
      int32_t unpackedSize = 0;
      if (std::vector<UHDM::range*>* unpackedDimensions =
              compileRanges(mod, fC, unpackedDimId, compileDesign, Reduce::No,
                            nullptr, instance, unpackedSize, false)) {
        UHDM::module_array* mod_array = s.MakeModule_array();
        mod_array->Ranges(unpackedDimensions);
        mod_array->VpiName(instName);
        mod_array->VpiFullName(modName);
        fC->populateCoreMembers(identifierId, identifierId, mod_array);
        for (auto r : *unpackedDimensions) r->VpiParent(mod_array);

        module_typespec* tps = s.MakeModule_typespec();
        tps->VpiName(fC->SymName(typespecId));
        fC->populateCoreMembers(typespecId, typespecId, tps);
        if (mod_array->Elem_typespec() == nullptr) {
          ref_typespec* tpsRef = s.MakeRef_typespec();
          tpsRef->VpiParent(mod_array);
          mod_array->Elem_typespec(tpsRef);
        }
        mod_array->Elem_typespec()->Actual_typespec(tps);
        tps->VpiParent(mod_array);
        VectorOfport* ports = s.MakePortVec();
        mod_array->Ports(ports);
        compileHighConn(mod, fC, compileDesign, instId, ports);
        for (auto p : *ports) p->VpiParent(mod_array);
        mod_array->Param_assigns(paramOverrides(mod_array));
        results.first.push_back(mod_array);
      }
    } else {
      // Simple instance
      UHDM::ref_module* m = s.MakeRef_module();
      m->VpiName(instName);
      m->VpiDefName(modName);
      fC->populateCoreMembers(identifierId, identifierId, m);
      VectorOfport* ports = s.MakePortVec();
      m->Ports(ports);
      m->Param_assigns(paramOverrides(m));
      results.second.push_back(m);
      compileHighConn(mod, fC, compileDesign, instId, ports);
      for (auto p : *ports) p->VpiParent(m);
    }
    hierInstId = fC->Sibling(hierInstId);
  }
  // A positional instance of a module whose definition the parser did not
  // know yet parses as a primitive's: Udp_instance children, with the
  // connections as bare expressions after the instance's name.
  for (NodeId udpInstId = fC->Child(id); udpInstId;
       udpInstId = fC->Sibling(udpInstId)) {
    if (fC->Type(udpInstId) != VObjectType::paUdp_instance) continue;
    NodeId instId = fC->Child(udpInstId);
    if (fC->Type(instId) != VObjectType::paName_of_instance) continue;
    NodeId identifierId = fC->Child(instId);
    UHDM::ref_module* m = s.MakeRef_module();
    m->VpiName(fC->SymName(identifierId));
    m->VpiDefName(modName);
    fC->populateCoreMembers(identifierId, identifierId, m);
    VectorOfport* ports = s.MakePortVec();
    m->Ports(ports);
    for (NodeId conn = fC->Sibling(instId); conn; conn = fC->Sibling(conn)) {
      port* p = s.MakePort();
      p->VpiParent(m);
      fC->populateCoreMembers(conn, conn, p);
      ports->push_back(p);
      checkForLoops(true);
      // The first connection is a Net_lvalue, its expression under it; the
      // others are Expression nodes, compiled whole (`a & b`, not `a`).
      const NodeId expId =
          fC->Type(conn) == VObjectType::paExpression ? conn : fC->Child(conn);
      if (any* exp = compileExpression(mod, fC, expId, compileDesign,
                                       Reduce::No, p, nullptr)) {
        p->High_conn(exp);
      }
      checkForLoops(false);
    }
    // A user-defined primitive's `#(...)` is a delay, not an override.
    const DesignComponent* def =
        compileDesign->getCompiler()->getDesign()->getComponentDefinition(
            modName);
    if (def == nullptr || def->getType() != VObjectType::paUdp_declaration)
      m->Param_assigns(paramOverrides(m));
    results.second.push_back(m);
  }
  return results;
}

uint32_t CompileHelper::getBuiltinType(VObjectType type) {
  switch (type) {
    case VObjectType::paNInpGate_And:
      return vpiAndPrim;
    case VObjectType::paNInpGate_Or:
      return vpiOrPrim;
    case VObjectType::paNInpGate_Nor:
      return vpiNorPrim;
    case VObjectType::paNInpGate_Nand:
      return vpiNandPrim;
    case VObjectType::paNInpGate_Xor:
      return vpiXorPrim;
    case VObjectType::paNInpGate_Xnor:
      return vpiXnorPrim;
    case VObjectType::paNOutGate_Buf:
      return vpiBufPrim;
    case VObjectType::paNOutGate_Not:
      return vpiNotPrim;
    case VObjectType::paPassEnSwitch_Tranif0:
      return vpiTranif0Prim;
    case VObjectType::paPassEnSwitch_Tranif1:
      return vpiTranif1Prim;
    case VObjectType::paPassEnSwitch_RTranif1:
      return vpiRtranif1Prim;
    case VObjectType::paPassEnSwitch_RTranif0:
      return vpiRtranif0Prim;
    case VObjectType::paPassSwitch_Tran:
      return vpiTranPrim;
    case VObjectType::paPassSwitch_RTran:
      return vpiRtranPrim;
    case VObjectType::paCmosSwitchType_Cmos:
      return vpiCmosPrim;
    case VObjectType::paCmosSwitchType_RCmos:
      return vpiRcmosPrim;
    case VObjectType::paEnableGateType_Bufif0:
      return vpiBufif0Prim;
    case VObjectType::paEnableGateType_Bufif1:
      return vpiBufif1Prim;
    case VObjectType::paEnableGateType_Notif0:
      return vpiNotif0Prim;
    case VObjectType::paEnableGateType_Notif1:
      return vpiNotif1Prim;
    case VObjectType::paMosSwitchType_NMos:
      return vpiNmosPrim;
    case VObjectType::paMosSwitchType_PMos:
      return vpiPmosPrim;
    case VObjectType::paMosSwitchType_RNMos:
      return vpiRnmosPrim;
    case VObjectType::paMosSwitchType_RPMos:
      return vpiRpmosPrim;
    case VObjectType::paPULLUP:
      return vpiPullupPrim;
    case VObjectType::paPULLDOWN:
      return vpiPulldownPrim;
    default:
      return 0;
  }
}

std::string CompileHelper::unnamedPrimitiveName(std::string_view primitive,
                                                const FileContent* fC,
                                                NodeId instance) {
  if (const size_t at = primitive.rfind('@'); at != std::string_view::npos)
    primitive.remove_prefix(at + 1);
  return StrCat("$", primitive, "$", fC->Line(instance), "_",
                fC->Column(instance));
}

void CompileHelper::compileUdpInstantiation(ModuleDefinition* mod,
                                            const FileContent* fC,
                                            CompileDesign* compileDesign,
                                            NodeId id,
                                            ValuedComponentI* instance) {
  VObjectTypeUnorderedSet insttypes = {VObjectType::paUdp_instance};
  UHDM::Serializer& s = compileDesign->getSerializer();
  std::vector<NodeId> hierInstIds = fC->sl_collect_all(id, insttypes, true);
  NodeId hierInstId;
  if (!hierInstIds.empty()) hierInstId = hierInstIds[0];
  NodeId udpDefId = fC->Child(id);
  if (!hierInstId) return;
  while (hierInstId) {
    // udp_instance ::= [ name_of_instance ] ( output_terminal , ... ): an
    // unnamed instance's first child is its output terminal.  It lost that
    // terminal and all the others, and took the name of the instance before
    // it in the statement.
    std::string_view instName;
    NodeId identifierId;
    NodeId Net_lvalue = fC->Child(hierInstId);
    if (fC->Type(Net_lvalue) == VObjectType::paName_of_instance) {
      identifierId = fC->Child(Net_lvalue);
      instName = fC->SymName(identifierId);
      Net_lvalue = fC->Sibling(Net_lvalue);
    }

    NodeId unpackedDimId;
    if (identifierId) unpackedDimId = fC->Sibling(identifierId);
    UHDM::udp* udp = s.MakeUdp();
    UHDM::primitive* gate = udp;
    if (unpackedDimId &&
        (fC->Type(unpackedDimId) == VObjectType::paUnpacked_dimension)) {
      // Vector instances
      int32_t size;
      VectorOfrange* ranges =
          compileRanges(mod, fC, unpackedDimId, compileDesign, Reduce::No,
                        nullptr, instance, size, false);
      if (mod->getPrimitiveArrays() == nullptr) {
        mod->setPrimitiveArrays(s.MakePrimitive_arrayVec());
      }
      UHDM::primitive_array* gate_array = s.MakeUdp_array();
      VectorOfprimitive* prims = s.MakePrimitiveVec();
      gate_array->Primitives(prims);
      gate_array->Ranges(ranges);
      prims->push_back(gate);
      mod->getPrimitiveArrays()->push_back(gate_array);
    } else {
      if (mod->getPrimitives() == nullptr) {
        mod->setPrimitives(s.MakePrimitiveVec());
      }
      mod->getPrimitives()->push_back(gate);
    }

    gate->VpiName(instName);
    gate->VpiDefName(fC->SymName(udpDefId));
    if (instName.empty())
      gate->VpiFullName(
          StrCat(mod->getName(), ".",
                 unnamedPrimitiveName(fC->SymName(udpDefId), fC, hierInstId)));
    fC->populateCoreMembers(id, id, gate);
    writePrimTerms(mod, fC, compileDesign, Net_lvalue, gate, 0, instance);
    hierInstId = fC->Sibling(hierInstId);
  }
}

int32_t CompileHelper::primTermDirection(int32_t vpiGateType, uint32_t index,
                                         uint32_t count) {
  switch (vpiGateType) {
    case vpiBufPrim:
    case vpiNotPrim:
      // buf / not: one or more outputs, then the input (28.5).
      return (index + 1 < count) ? vpiOutput : vpiInput;
    case vpiTranPrim:
    case vpiRtranPrim:
      // tran / rtran: two bidirectional terminals (28.8).
      return vpiInout;
    case vpiTranif0Prim:
    case vpiTranif1Prim:
    case vpiRtranif0Prim:
    case vpiRtranif1Prim:
      // tranif / rtranif: two bidirectional terminals, then the control.
      return (index < 2) ? vpiInout : vpiInput;
    default:
      // Every other gate and switch, and a UDP: the output first.
      return (index == 0) ? vpiOutput : vpiInput;
  }
}

void CompileHelper::writePrimTerms(ModuleDefinition* mod, const FileContent* fC,
                                   CompileDesign* compileDesign, NodeId id,
                                   primitive* prim, int32_t vpiGateType,
                                   ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  VectorOfprim_term* terms = s.MakePrim_termVec();
  prim->Prim_terms(terms);
  uint32_t count = 0;
  for (NodeId t = id; t; t = fC->Sibling(t)) ++count;
  uint32_t index = 0;
  while (id) {
    prim_term* term = s.MakePrim_term();
    terms->push_back(term);
    // The first terminal is a Net_lvalue, its expression under it; the
    // others are Expression nodes, compiled whole (`a & b`, not `a`).
    NodeId expId =
        fC->Type(id) == VObjectType::paExpression ? id : fC->Child(id);
    expr* hconn = (expr*)compileExpression(mod, fC, expId, compileDesign,
                                           Reduce::No, nullptr);
    hconn->VpiParent(prim);
    term->Expr(hconn);
    fC->populateCoreMembers(id, id, term);
    term->VpiParent(prim);
    term->VpiTermIndex(index);
    term->VpiDirection(primTermDirection(vpiGateType, index, count));
    index++;

    id = fC->Sibling(id);
  }
}

void CompileHelper::compileGateInstantiation(ModuleDefinition* mod,
                                             const FileContent* fC,
                                             CompileDesign* compileDesign,
                                             NodeId id,
                                             ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  UHDM::primitive* gate = nullptr;
  UHDM::primitive_array* gate_array = nullptr;
  NodeId gatenode = fC->Child(fC->Parent(id));
  VObjectType gatetype = fC->Type(gatenode);
  int32_t vpiGateType = getBuiltinType(gatetype);
  // The instance name is optional (IEEE 1800-2017 28.3): an unnamed
  // instance's first child is its first terminal, which was taken for the
  // name -- the gate lost its output terminal and was named after its
  // definition.
  NodeId Name;
  NodeId Unpacked_dimension;
  NodeId Net_lvalue = fC->Child(id);
  if (fC->Type(Net_lvalue) == VObjectType::paName_of_instance) {
    Name = fC->Child(Net_lvalue);
    Unpacked_dimension = fC->Sibling(Name);
    Net_lvalue = fC->Sibling(Net_lvalue);
  }
  if (vpiGateType == vpiPmosPrim || vpiGateType == vpiRpmosPrim ||
      vpiGateType == vpiNmosPrim || vpiGateType == vpiRnmosPrim ||
      vpiGateType == vpiCmosPrim || vpiGateType == vpiRcmosPrim ||
      vpiGateType == vpiTranif1Prim || vpiGateType == vpiTranif0Prim ||
      vpiGateType == vpiRtranif1Prim || vpiGateType == vpiRtranif0Prim ||
      vpiGateType == vpiTranPrim || vpiGateType == vpiRtranPrim) {
    gate = s.MakeSwitch_tran();
    if (fC->Type(Unpacked_dimension) == VObjectType::paUnpacked_dimension) {
      gate_array = s.MakeSwitch_array();
      VectorOfprimitive* prims = s.MakePrimitiveVec();
      int32_t size;
      VectorOfrange* ranges =
          compileRanges(mod, fC, Unpacked_dimension, compileDesign, Reduce::No,
                        nullptr, instance, size, false);
      gate_array->Primitives(prims);
      gate_array->Ranges(ranges);
      prims->push_back(gate);
      if (mod->getPrimitiveArrays() == nullptr) {
        mod->setPrimitiveArrays(s.MakePrimitive_arrayVec());
      }
      mod->getPrimitiveArrays()->push_back(gate_array);
    } else {
      if (mod->getPrimitives() == nullptr) {
        mod->setPrimitives(s.MakePrimitiveVec());
      }
      mod->getPrimitives()->push_back(gate);
    }
    gate->VpiPrimType(vpiGateType);
  } else {
    gate = s.MakeGate();
    if (fC->Type(Unpacked_dimension) == VObjectType::paUnpacked_dimension) {
      gate_array = s.MakeGate_array();
      gate_array->VpiName(fC->SymName(Name));
      fC->populateCoreMembers(id, id, gate_array);
      VectorOfprimitive* prims = s.MakePrimitiveVec();
      gate_array->Primitives(prims);
      int32_t size;
      if (VectorOfrange* ranges =
              compileRanges(mod, fC, Unpacked_dimension, compileDesign,
                            Reduce::No, gate_array, instance, size, false)) {
        gate_array->Ranges(ranges);
      }
      gate->VpiParent(gate_array);
      prims->push_back(gate);
      if (mod->getPrimitiveArrays() == nullptr) {
        mod->setPrimitiveArrays(s.MakePrimitive_arrayVec());
      }
      mod->getPrimitiveArrays()->push_back(gate_array);
    } else {
      if (mod->getPrimitives() == nullptr) {
        mod->setPrimitives(s.MakePrimitiveVec());
      }
      mod->getPrimitives()->push_back(gate);
    }

    gate->VpiPrimType(vpiGateType);
  }
  /*
  if (UHDM::VectorOfexpr* delays = child->getNetlist()->delays()) {
    if (delays->size() == 1) {
      gate->Delay((*delays)[0]);
    }
  }
  */
  if (gate) {
    const std::string defName = UhdmWriter::builtinGateName(gatetype);
    if (Name) {
      gate->VpiName(fC->SymName(Name));
    } else {
      gate->VpiFullName(
          StrCat(mod->getName(), ".", unnamedPrimitiveName(defName, fC, id)));
    }
    gate->VpiDefName(defName);
    fC->populateCoreMembers(id, id, gate);
  }
  writePrimTerms(mod, fC, compileDesign, Net_lvalue, gate, vpiGateType,
                 instance);
}

void CompileHelper::compileHighConn(ModuleDefinition* component,
                                    const FileContent* fC,
                                    CompileDesign* compileDesign, NodeId instId,
                                    VectorOfport* ports) {
  NodeId list_of_ports = fC->Sibling(instId);
  UHDM::Serializer& s = compileDesign->getSerializer();
  NodeId Port_connection = fC->Child(list_of_ports);
  // `mod inst ();` is one empty ordered connection and no port; of more,
  // an empty one keeps its place (`dff u0 (q, , clk)`: q_bar unconnected),
  // as the elaborated instance has it.
  int ordered = 0;
  for (NodeId c = Port_connection; c; c = fC->Sibling(c))
    if (fC->Type(c) == VObjectType::paOrdered_port_connection) ordered++;

  while (Port_connection) {
    if (fC->Type(Port_connection) == VObjectType::paOrdered_port_connection) {
      NodeId child = fC->Child(Port_connection);
      if (child || ordered > 1) {
        port* p = s.MakePort();
        ports->push_back(p);
        fC->populateCoreMembers(Port_connection, Port_connection, p);
        if (child) {
          checkForLoops(true);
          if (any* exp = compileExpression(component, fC, child, compileDesign,
                                           Reduce::No, p, nullptr)) {
            p->High_conn(exp);
          }
          checkForLoops(false);
        }
      }
    } else if (fC->Type(Port_connection) ==
               VObjectType::paNamed_port_connection) {
      NodeId formalName = fC->Child(Port_connection);
      if (fC->Type(formalName) == VObjectType::paAttribute_instance) {
        formalName = fC->Sibling(formalName);
      }
      if (fC->Type(formalName) == VObjectType::paDOTSTAR) {
        constant* c = s.MakeConstant();
        c->VpiValue("STRING:.*");
        c->VpiDecompile(".*");
        fC->populateCoreMembers(Port_connection, Port_connection, c);
        port* p = s.MakePort();
        fC->populateCoreMembers(Port_connection, Port_connection, p);
        p->High_conn(c);
        c->VpiParent(p);
        ports->push_back(p);
      } else {
        NodeId openParens = fC->Sibling(formalName);
        NodeId expId = fC->Sibling(openParens);
        port* p = s.MakePort();
        ports->push_back(p);
        fC->populateCoreMembers(Port_connection, Port_connection, p);
        // An open connection (.p()) still names its formal.
        p->VpiName(fC->SymName(formalName));
        if (!openParens) {
          // `.p`: connected to the object of its name (IEEE 1800-2017
          // 23.3.2.3), as the elaborated instance has it.
          checkForLoops(true);
          if (any* exp =
                  compileExpression(component, fC, formalName, compileDesign,
                                    Reduce::No, p, nullptr)) {
            p->High_conn(exp);
          }
          checkForLoops(false);
        } else if (fC->Type(expId) != VObjectType::paCLOSE_PARENS) {
          if (expId) {  // (.p, ...)
            checkForLoops(true);
            if (any* exp =
                    compileExpression(component, fC, expId, compileDesign,
                                      Reduce::No, p, nullptr)) {
              p->High_conn(exp);
            }
            checkForLoops(false);
          }
        }
      }
    }
    Port_connection = fC->Sibling(Port_connection);
  }
}

initial* CompileHelper::compileInitialBlock(DesignComponent* component,
                                            const FileContent* fC,
                                            NodeId initial_construct,
                                            CompileDesign* compileDesign) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  compileDesign->lockSerializer();
  initial* init = s.MakeInitial();
  fC->populateCoreMembers(initial_construct, initial_construct, init);
  NodeId Statement_or_null = fC->Child(initial_construct);
  if (VectorOfany* stmts = compileStmt(component, fC, Statement_or_null,
                                       compileDesign, Reduce::No, init)) {
    init->Stmt((*stmts)[0]);
  }
  compileDesign->unlockSerializer();
  return init;
}

final_stmt* CompileHelper::compileFinalBlock(DesignComponent* component,
                                             const FileContent* fC,
                                             NodeId final_construct,
                                             CompileDesign* compileDesign) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  compileDesign->lockSerializer();
  final_stmt* final = s.MakeFinal_stmt();
  fC->populateCoreMembers(final_construct, final_construct, final);
  NodeId Statement_or_null = fC->Child(final_construct);
  if (VectorOfany* stmts = compileStmt(component, fC, Statement_or_null,
                                       compileDesign, Reduce::No, final)) {
    final->Stmt((*stmts)[0]);
  }
  compileDesign->unlockSerializer();
  return final;
}

UHDM::atomic_stmt* CompileHelper::compileProceduralTimingControlStmt(
    DesignComponent* component, const FileContent* fC,
    NodeId Procedural_timing_control, CompileDesign* compileDesign,
    UHDM::any* pstmt, ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  /*
  n<#100> u<70> t<IntConst> p<71> l<7>
  n<> u<71> t<Delay_control> p<72> c<70> l<7>
  n<> u<72> t<Procedural_timing_control> p<88> c<71> s<87> l<7>
  */

  NodeId Delay_control = fC->Child(Procedural_timing_control);
  if (fC->Type(Delay_control) == VObjectType::paEvent_control) {
    return compileEventControlStmt(component, fC, Procedural_timing_control,
                                   compileDesign, pstmt, instance);
  }
  NodeId IntConst = fC->Child(Delay_control);
  const std::string_view value = fC->SymName(IntConst);
  UHDM::delay_control* dc = s.MakeDelay_control();
  if (value[0] == '#') {
    dc->VpiDelay(value);
  } else {
    ref_obj* ref = s.MakeRef_obj();
    ref->VpiName(value);
    ref->VpiParent(pstmt);
    fC->populateCoreMembers(IntConst, IntConst, ref);
    dc->Delay(ref);
  }
  fC->populateCoreMembers(Delay_control, Delay_control, dc);
  NodeId Statement_or_null = fC->Sibling(Procedural_timing_control);
  if (Statement_or_null) {
    VectorOfany* st = compileStmt(component, fC, Statement_or_null,
                                  compileDesign, Reduce::No, dc, instance);
    if (st) {
      any* stmt = (*st)[0];
      dc->Stmt(stmt);
      stmt->VpiParent(dc);
    } else {
      // Malformed AST due to grammar for: #1 t
      NodeId unit = fC->Child(IntConst);
      if (unit) {
        unit = fC->Child(unit);  // StringConst child of Instance_name
        const std::string_view name = fC->SymName(unit);
        std::pair<task_func*, DesignComponent*> ret =
            getTaskFunc(name, component, compileDesign, nullptr, nullptr);
        task_func* tf = ret.first;
        any* call = nullptr;
        if (tf) {
          if (tf->UhdmType() == uhdmfunction) {
            func_call* fcall = s.MakeFunc_call();
            fcall->Function(any_cast<function*>(tf));
            call = fcall;
          } else {
            task_call* tcall = s.MakeTask_call();
            tcall->Task(any_cast<task*>(tf));
            call = tcall;
          }
        }
        if (call) {
          fC->populateCoreMembers(fC->Child(unit), fC->Child(unit), call);
          dc->Stmt(call);
          call->VpiParent(dc);
        }
      }
    }
  }
  return dc;
}

UHDM::atomic_stmt* CompileHelper::compileDelayControl(
    DesignComponent* component, const FileContent* fC,
    NodeId Procedural_timing_control, CompileDesign* compileDesign,
    UHDM::any* pexpr, ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();

  NodeId Delay_control = fC->Child(Procedural_timing_control);
  if (fC->Type(Delay_control) == VObjectType::paEvent_control) {
    return compileEventControlStmt(component, fC, Procedural_timing_control,
                                   compileDesign, pexpr, instance);
  }
  NodeId IntConst = fC->Child(Delay_control);
  const std::string_view value = fC->SymName(IntConst);
  UHDM::delay_control* dc = s.MakeDelay_control();
  dc->VpiDelay(value);
  dc->VpiParent(pexpr);
  fC->populateCoreMembers(fC->Child(Delay_control), fC->Child(Delay_control),
                          dc);
  return dc;
}

always* CompileHelper::compileAlwaysBlock(DesignComponent* component,
                                          const FileContent* fC, NodeId id,
                                          CompileDesign* compileDesign,
                                          ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  compileDesign->lockSerializer();
  always* always = s.MakeAlways();
  NodeId always_keyword = fC->Child(id);
  switch (fC->Type(always_keyword)) {
    case VObjectType::paALWAYS:
      always->VpiAlwaysType(vpiAlways);
      break;
    case VObjectType::paALWAYS_COMB:
      always->VpiAlwaysType(vpiAlwaysComb);
      break;
    case VObjectType::paALWAYS_FF:
      always->VpiAlwaysType(vpiAlwaysFF);
      break;
    case VObjectType::paALWAYS_LATCH:
      always->VpiAlwaysType(vpiAlwaysLatch);
      break;
    default:
      break;
  }
  NodeId Statement = fC->Sibling(always_keyword);
  // `always_comb (* xprop_off *) begin … end` (pulp_riscv_dbg dm_csrs /
  // dm_mem): the attribute instance sits between the keyword and the
  // statement; taking it as the statement raised UH0701 "Unsupported
  // statement Attr_spec" and DROPPED the whole always block.
  while (Statement && fC->Type(Statement) == VObjectType::paAttribute_instance)
    Statement = fC->Sibling(Statement);
  NodeId Statement_item = fC->Child(Statement);
  // … or the attribute instance is the Statement's first child.
  while (Statement_item &&
         fC->Type(Statement_item) == VObjectType::paAttribute_instance)
    Statement_item = fC->Sibling(Statement_item);
  VectorOfany* stmts = nullptr;
  if (fC->Type(Statement_item) == VObjectType::slStringConst) {
    stmts = compileStmt(component, fC, Statement_item, compileDesign,
                        Reduce::No, always, instance);
  } else {
    NodeId the_stmt = fC->Child(Statement_item);
    stmts = compileStmt(component, fC, the_stmt, compileDesign, Reduce::No,
                        always, instance);
  }
  if (stmts) {
    any* stmt = (*stmts)[0];
    always->Stmt(stmt);
    stmt->VpiParent(always);
  }

  fC->populateCoreMembers(id, id, always);
  compileDesign->unlockSerializer();
  return always;
}

bool CompileHelper::isMultidimensional(UHDM::typespec* ts,
                                       DesignComponent* component) {
  bool isMultiDimension = false;
  if (ts) {
    UHDM_OBJECT_TYPE ttps = ts->UhdmType();
    if (ttps == uhdmlogic_typespec) {
      logic_typespec* lts = (logic_typespec*)ts;
      if (lts->Ranges() && lts->Ranges()->size() > 1) isMultiDimension = true;
    } else if (ttps == uhdmarray_typespec) {
      array_typespec* lts = (array_typespec*)ts;
      if (lts->Ranges() && lts->Ranges()->size() > 1) isMultiDimension = true;
    } else if (ttps == uhdmpacked_array_typespec) {
      packed_array_typespec* lts = (packed_array_typespec*)ts;
      if (lts->Elem_typespec() && lts->Elem_typespec()->Actual_typespec() &&
          (lts->Elem_typespec()->Actual_typespec()->UhdmType() ==
           uhdmstruct_typespec)) {
        isMultiDimension = true;
      } else {
        if (lts->Ranges() && lts->Ranges()->size() > 1) isMultiDimension = true;
      }
    } else if (ttps == uhdmbit_typespec) {
      bit_typespec* lts = (bit_typespec*)ts;
      if (lts->Ranges() && lts->Ranges()->size() > 1) isMultiDimension = true;
    } else if (ttps == uhdmstruct_typespec) {
      // isMultiDimension = true;
    }
  }
  return isMultiDimension;
}

bool CompileHelper::isDecreasingRange(UHDM::typespec* ts,
                                      DesignComponent* component) {
  if (ts) {
    UHDM_OBJECT_TYPE ttps = ts->UhdmType();
    range* r = nullptr;
    if (ttps == uhdmlogic_typespec) {
      logic_typespec* lts = (logic_typespec*)ts;
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
    } else if (ttps == uhdmarray_typespec) {
      array_typespec* lts = (array_typespec*)ts;
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
    } else if (ttps == uhdmpacked_array_typespec) {
      packed_array_typespec* lts = (packed_array_typespec*)ts;
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
    } else if (ttps == uhdmbit_typespec) {
      bit_typespec* lts = (bit_typespec*)ts;
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
    }
    if (r) {
      bool invalidValue = false;
      UHDM::ExprEval eval;
      int64_t lv = eval.get_value(invalidValue, r->Left_expr());
      int64_t rv = eval.get_value(invalidValue, r->Right_expr());
      if ((invalidValue == false) && (lv > rv)) return true;
    }
  }
  return false;
}

UHDM::any* CompileHelper::defaultPatternAssignment(const UHDM::typespec* tps,
                                                   UHDM::any* exp,
                                                   DesignComponent* component,
                                                   CompileDesign* compileDesign,
                                                   ValuedComponentI* instance) {
  any* result = exp;
  if (tps == nullptr) {
    return result;
  }
  if (exp == nullptr) {
    return result;
  }
  UHDM::Serializer& s = compileDesign->getSerializer();
  FileSystem* const fileSystem = FileSystem::getInstance();
  bool invalidValue = false;
  int32_t ncsize = 32;
  range* r = nullptr;
  // Every unpacked dimension, not just the outermost: a `default:` pattern
  // fills the INNERMOST elements, so a 2-D array needs a nested expansion.
  const VectorOfrange* allRanges = nullptr;
  UHDM_OBJECT_TYPE ttps = tps->UhdmType();
  UHDM_OBJECT_TYPE baseType = uhdmint_typespec;
  if (ttps == uhdmlogic_typespec) {
    logic_typespec* lts = (logic_typespec*)tps;
    baseType = uhdmlogic_typespec;
    if (lts->Ranges() && !lts->Ranges()->empty()) {
      r = (*lts->Ranges())[0];
    }
    ncsize = 1;
  } else if (ttps == uhdmarray_typespec) {
    array_typespec* lts = (array_typespec*)tps;
    typespec* ets = nullptr;
    if (ref_typespec* rt = lts->Elem_typespec()) {
      ets = rt->Actual_typespec();
    }
    if (ets != nullptr) {
      baseType = ets->UhdmType();
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
        allRanges = lts->Ranges();
      }
      ncsize = Bits(
          ets, invalidValue, component, compileDesign, Reduce::Yes, instance,
          fileSystem->toPathId(ets->VpiFile(),
                               compileDesign->getCompiler()->getSymbolTable()),
          ets->VpiLineNo(), false);
    }
  } else if (ttps == uhdmpacked_array_typespec) {
    packed_array_typespec* lts = (packed_array_typespec*)tps;
    typespec* ets = nullptr;
    if (ref_typespec* rt = lts->Elem_typespec()) {
      ets = rt->Actual_typespec();
    }
    if (ets != nullptr) {
      baseType = ets->UhdmType();
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
      ncsize = Bits(
          ets, invalidValue, component, compileDesign, Reduce::Yes, instance,
          fileSystem->toPathId(ets->VpiFile(),
                               compileDesign->getCompiler()->getSymbolTable()),
          ets->VpiLineNo(), false);
    }
  } else if (ttps == uhdmbit_typespec) {
    bit_typespec* lts = (bit_typespec*)tps;
    baseType = uhdmbit_typespec;
    if (lts->Ranges() && !lts->Ranges()->empty()) {
      r = (*lts->Ranges())[0];
    }
    ncsize = 1;
  } else if (ttps == uhdmint_typespec) {
    ncsize = 32;
  } else if (ttps == uhdminteger_typespec) {
    ncsize = 32;
  } else if (ttps == uhdmshort_int_typespec) {
    ncsize = 16;
  } else if (ttps == uhdmbyte_typespec) {
    ncsize = 8;
  }

  if (exp->UhdmType() == uhdmoperation) {
    operation* op = (operation*)exp;
    VectorOfany* operands = op->Operands();
    int32_t opType = op->VpiOpType();
    switch (opType) {
      case vpiCastOp: {
        const typespec* optps = nullptr;
        if (const ref_typespec* rt = op->Typespec()) {
          optps = rt->Actual_typespec();
        }
        if (optps == nullptr) break;
        UHDM_OBJECT_TYPE ottps = optps->UhdmType();
        any* op0 = (*operands)[0];
        if (op0->UhdmType() == uhdmoperation) {
          operation* oper0 = (operation*)op0;
          int32_t op0Type = oper0->VpiOpType();
          if (op0Type == vpiConcatOp) {
            VectorOfany* operandsConcat = oper0->Operands();
            any* op0Concat = (*operandsConcat)[0];
            if (op0Concat->VpiName() == "default") {
              bool invalidValue = false;
              UHDM::ExprEval eval;
              uint64_t val0 =
                  eval.get_value(invalidValue, (expr*)(*operandsConcat)[1]);
              constant* c = s.MakeConstant();
              if (ottps == uhdmint_typespec) {
                int_typespec* itps = (int_typespec*)optps;
                if (itps->VpiSigned()) {
                  if (val0 == 1) {
                    c->VpiDecompile(std::to_string(-1));
                    c->VpiValue("INT:" + std::to_string(-1));
                    c->VpiSize(32);
                    c->VpiConstType(vpiIntConst);
                    result = c;
                  } else {
                    c->VpiDecompile(std::to_string(0));
                    c->VpiValue("INT:" + std::to_string(0));
                    c->VpiSize(32);
                    c->VpiConstType(vpiIntConst);
                    result = c;
                  }
                } else {
                  if (val0 == 1) {
                    c->VpiDecompile(std::to_string(UINT_MAX));
                    c->VpiValue("UINT:" + std::to_string(UINT_MAX));
                    c->VpiSize(32);
                    c->VpiConstType(vpiUIntConst);
                    result = c;
                  } else {
                    c->VpiDecompile(std::to_string(0));
                    c->VpiValue("UINT:" + std::to_string(0));
                    c->VpiSize(32);
                    c->VpiConstType(vpiUIntConst);
                    result = c;
                  }
                }
              }
            }
          }
        }
        break;
      }
      case vpiAssignmentPatternOp: {
        any* op0 = (*operands)[0];
        if (op0->UhdmType() == uhdmtagged_pattern) {
          tagged_pattern* pattern = (tagged_pattern*)op0;
          const typespec* ptps = nullptr;
          if (const UHDM::ref_typespec* rt = pattern->Typespec()) {
            ptps = rt->Actual_typespec();
          }
          if (ptps == nullptr) break;
          if (ptps->VpiName() == "default") {
            UHDM::ExprEval eval;
            expr* expat = (expr*)pattern->Pattern();
            if (expat == nullptr) break;
            // The pattern value is only RESIZABLE when it is a constant.
            // `'{default: v}` over an array whose element is a struct names a
            // struct-valued expression -- a parameter reference or a nested
            // assignment pattern -- and any_cast then yields nullptr:
            // dereferencing it segfaulted the elaborator on every such
            // declaration (CV32E40X's `parameter pma_cfg_t
            // PMA_CFG[PMA_NUM_REGIONS-1:0] = '{default: PMA_R_DEFAULT}`).
            constant* c = any_cast<constant*>(expat);
            int32_t psize = expat->VpiSize();
            if (c != nullptr) {
              if (psize == -1) {
                adjustUnsized(c, ncsize);
                c->VpiSize(ncsize);
              } else {
                if (ncsize < c->VpiSize()) c->VpiSize(ncsize);
              }
            }
            if (r) {
              bool invalidValue = false;
              UHDM::ExprEval eval;
              expr* lexp = reduceExpr(
                  r->Left_expr(), invalidValue, component, compileDesign,
                  instance,
                  fileSystem->toPathId(
                      r->VpiFile(),
                      compileDesign->getCompiler()->getSymbolTable()),
                  r->VpiLineNo(), nullptr);
              expr* rexp = reduceExpr(
                  r->Right_expr(), invalidValue, component, compileDesign,
                  instance,
                  fileSystem->toPathId(
                      r->VpiFile(),
                      compileDesign->getCompiler()->getSymbolTable()),
                  r->VpiLineNo(), nullptr);
              uint64_t lv = eval.get_uvalue(invalidValue, lexp);
              uint64_t rv = eval.get_uvalue(invalidValue, rexp);
              if (invalidValue == false) {
                uint32_t max = std::max(lv, rv);
                uint32_t min = std::min(lv, rv);
                uint32_t size = max - min + 1;
                if (baseType == uhdmint_typespec) {
                  // Sizes of the REMAINING unpacked dimensions.  Expanding only
                  // the outermost one (the historical behaviour) leaves each
                  // row of `int P [N-1:0][0:1] = '{default: v}` holding the
                  // bare element value, so `P[i][j]` has nothing to select and
                  // does not reduce -- which is how axi_id_serialize's
                  // `ret[IdMap[i][0]] = IdMap[i][1]` stopped the const function
                  // `map_slv_ids()` from folding at all.
                  std::vector<uint32_t> dims{size};
                  if (allRanges) {
                    for (uint32_t d = 1; d < allRanges->size(); d++) {
                      range* rd = (*allRanges)[d];
                      bool dInvalid = false;
                      expr* dl = reduceExpr(
                          rd->Left_expr(), dInvalid, component, compileDesign,
                          instance,
                          fileSystem->toPathId(
                              rd->VpiFile(),
                              compileDesign->getCompiler()->getSymbolTable()),
                          rd->VpiLineNo(), nullptr);
                      expr* dr = reduceExpr(
                          rd->Right_expr(), dInvalid, component, compileDesign,
                          instance,
                          fileSystem->toPathId(
                              rd->VpiFile(),
                              compileDesign->getCompiler()->getSymbolTable()),
                          rd->VpiLineNo(), nullptr);
                      uint64_t dlv = eval.get_uvalue(dInvalid, dl);
                      uint64_t drv = eval.get_uvalue(dInvalid, dr);
                      if (dInvalid) {
                        dims.clear();
                        break;
                      }
                      dims.push_back(static_cast<uint32_t>(
                          std::max(dlv, drv) - std::min(dlv, drv) + 1));
                    }
                  }
                  if (!dims.empty()) {
                    std::function<any*(size_t)> build = [&](size_t d) -> any* {
                      if (d == dims.size()) return c ? (any*)c : (any*)expat;
                      array_expr* array = s.MakeArray_expr();
                      VectorOfexpr* exprs = s.MakeExprVec();
                      array->Exprs(exprs);
                      for (uint32_t i = 0; i < dims[d]; i++)
                        exprs->push_back((expr*)build(d + 1));
                      return array;
                    };
                    result = build(0);
                  }
                }
              }
            }
          }
        }
        break;
      }
      case vpiMultiAssignmentPatternOp: {
        any* op1 = operands->at(1);
        if (op1->UhdmType() == uhdmoperation) {
          operation* oper = (operation*)op1;
          if (oper->VpiOpType() == vpiConcatOp) {
            VectorOfany* opers = oper->Operands();
            constant* c = any_cast<constant*>(opers->at(0));
            if (c) {
              int32_t psize = c->VpiSize();
              if (psize == -1) {
                adjustUnsized(c, ncsize);
                c->VpiSize(ncsize);
              }
            }
          }
        }
        break;
      }
      default:
        break;
    }
  }

  return result;
}

bool CompileHelper::compileParameterDeclaration(
    DesignComponent* component, const FileContent* fC, NodeId nodeId,
    CompileDesign* compileDesign, Reduce reduce, bool localParam,
    ValuedComponentI* instance, bool port_param, bool muteErrors) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  compileDesign->lockSerializer();
  std::vector<UHDM::any*>* parameters = component->getParameters();
  if (parameters == nullptr) {
    component->setParameters(s.MakeAnyVec());
    parameters = component->getParameters();
  }
  UHDM::VectorOfparam_assign* param_assigns = component->getParam_assigns();
  if (param_assigns == nullptr) {
    component->setParam_assigns(s.MakeParam_assignVec());
    param_assigns = component->getParam_assigns();
  }
  if (fC->Type(nodeId) == VObjectType::paList_of_type_assignments) {
    // Type param
    NodeId typeNameId = fC->Child(nodeId);
    while (typeNameId) {
      NodeId ntype = fC->Sibling(typeNameId);
      bool skip = false;
      if (ntype && fC->Type(ntype) == VObjectType::paData_type) {
        ntype = fC->Child(ntype);
        if (fC->Type(ntype) == VObjectType::paVIRTUAL)
          ntype = fC->Sibling(ntype);
        skip = true;
      } else {
        ntype = InvalidNodeId;
      }
      UHDM::type_parameter* p = s.MakeType_parameter();
      p->VpiName(fC->SymName(typeNameId));
      fC->populateCoreMembers(typeNameId, typeNameId, p);
      if (typespec* tps = compileTypespec(component, fC, ntype, compileDesign,
                                          Reduce::No, p, nullptr, false)) {
        if (p->Typespec() == nullptr) {
          ref_typespec* tpsRef = s.MakeRef_typespec();
          tpsRef->VpiParent(p);
          p->Typespec(tpsRef);
        }
        p->Typespec()->Actual_typespec(tps);
        tps->VpiParent(p);
      }
      if (localParam) {
        p->VpiLocalParam(true);
      }
      parameters->push_back(p);
      Parameter* param = new Parameter(fC, typeNameId, fC->SymName(typeNameId),
                                       ntype, port_param);
      param->setTypeParam();
      param->setUhdmParam(p);
      component->insertParameter(param);
      typeNameId = fC->Sibling(typeNameId);
      if (skip) typeNameId = fC->Sibling(typeNameId);
    }

  } else if (fC->Type(nodeId) == VObjectType::paTYPE) {
    // Type param
    NodeId list_of_param_assignments = fC->Sibling(nodeId);
    NodeId Param_assignment = fC->Child(list_of_param_assignments);
    while (Param_assignment) {
      NodeId Identifier = fC->Child(Param_assignment);
      NodeId Constant_param_expression = fC->Sibling(Identifier);
      UHDM::type_parameter* p = s.MakeType_parameter();
      p->VpiName(fC->SymName(Identifier));
      fC->populateCoreMembers(Identifier, Identifier, p);
      NodeId Data_type = fC->Child(Constant_param_expression);
      // `parameter type T = type(expr)` (IEEE 1800-2023 6.23): the type
      // operator parses as a constant expression wrapping a Type_reference;
      // hand compileTypespec the Type_reference itself, which it resolves to
      // the expression's type.  Through the wrappers it reached
      // compileExpression, which reported UH0700 and left T untyped.
      {
        NodeId n = Data_type;
        while (n && fC->Child(n) && !fC->Sibling(fC->Child(n)) &&
               (fC->Type(n) == VObjectType::paConstant_mintypmax_expression ||
                fC->Type(n) == VObjectType::paConstant_expression ||
                fC->Type(n) == VObjectType::paConstant_primary))
          n = fC->Child(n);
        if (n && fC->Type(n) == VObjectType::paType_reference) Data_type = n;
      }
      typespec* tps = compileTypespec(component, fC, Data_type, compileDesign,
                                      Reduce::No, p, nullptr, false);
      typespec* borrowed_tps = nullptr;

      // `parameter type X = <other type> [msb:lsb]` — a named type carrying a
      // PACKED DIMENSION.  The grammar parses this as an EXPRESSION (a
      // Constant_primary naming the type, with a Constant_select holding the
      // range) rather than as a data type, so compileTypespec sizes it as a
      // plain integer: `type rt_t = resp_id_t [DEPTH-1:0]` came out 32 bits
      // regardless of the element type (CVA6 hpdcache_mem_resp_demux's
      // rt_t, 32 instead of 8).  Detect the shape and build the
      // packed_array_typespec the declaration actually means.
      {
        NodeId elemNameId = Data_type;
        while (elemNameId && fC->Type(elemNameId) != VObjectType::slStringConst)
          elemNameId = fC->Child(elemNameId);
        NodeId selectId = elemNameId ? fC->Sibling(elemNameId) : InvalidNodeId;
        // Constant_select -> [Constant_bit_select] Constant_part_select_range
        NodeId rangeId;
        if (selectId && fC->Type(selectId) == VObjectType::paConstant_select) {
          for (NodeId c = fC->Child(selectId); c; c = fC->Sibling(c)) {
            if (fC->Type(c) == VObjectType::paConstant_part_select_range) {
              NodeId cr = fC->Child(c);
              if (cr && fC->Type(cr) == VObjectType::paConstant_range)
                rangeId = cr;
              break;
            }
          }
        }
        if (rangeId) {
          // Element type: another type parameter in this same list (the
          // common case), else whatever compileTypespec makes of the bare
          // name on its own.
          typespec* elemTs = nullptr;
          const std::string_view elemName = fC->SymName(elemNameId);
          for (UHDM::any* prev : *parameters) {
            if (prev == p) continue;
            if (prev->UhdmType() != UHDM::uhdmtype_parameter) continue;
            if (prev->VpiName() != elemName) continue;
            if (UHDM::ref_typespec* prt =
                    ((UHDM::type_parameter*)prev)->Typespec())
              elemTs = prt->Actual_typespec();
            break;
          }
          if (elemTs == nullptr)
            elemTs = compileTypespec(component, fC, elemNameId, compileDesign,
                                     Reduce::No, p, nullptr, false);
          NodeId lexpr = fC->Child(rangeId);
          NodeId rexpr = lexpr ? fC->Sibling(lexpr) : InvalidNodeId;
          if (elemTs && lexpr && rexpr) {
            packed_array_typespec* pats = s.MakePacked_array_typespec();
            ref_typespec* elemRef = s.MakeRef_typespec();
            elemRef->Actual_typespec(elemTs);
            elemRef->VpiParent(pats);
            // Record WHICH type the element came from.  When that name is a
            // `parameter type` this resolved to its DECLARATION DEFAULT, and
            // an instance that overrides the parameter needs the element
            // re-resolved against its own binding — elabTypeParameter_ uses
            // this name to do that.  Without it a child declared
            // `parameter type id_t = logic` and instantiated with a 2-bit
            // type keeps a 1-BIT element, and `arr[idx]` degenerates into an
            // unscaled bit select (CVA6 hpdcache_mem_resp_demux's routing).
            elemRef->VpiName(elemName);
            pats->Elem_typespec(elemRef);
            range* rg = s.MakeRange();
            rg->Left_expr((expr*)compileExpression(
                component, fC, lexpr, compileDesign, Reduce::No, rg, nullptr));
            rg->Right_expr((expr*)compileExpression(
                component, fC, rexpr, compileDesign, Reduce::No, rg, nullptr));
            rg->VpiParent(pats);
            VectorOfrange* rgs = s.MakeRangeVec();
            rgs->push_back(rg);
            pats->Ranges(rgs);
            fC->populateCoreMembers(Data_type, Data_type, pats);
            // Do NOT re-parent elemTs: like the chained case below, the
            // element typespec still belongs to its own declaration.
            tps = pats;
          }
        }
      }

      if (tps == nullptr) {
        // `parameter type A = B` where B is ANOTHER type parameter of the
        // same list.  compileTypespec is called with no instance here, so
        // its paExpression case cannot bindTypespec(B) and returns null —
        // the parameter is then left with NO typespec at all, and every
        // port declared `A` collapses to 1 bit (CVA6's hpdcache modules
        // chain `parameter type fifo_data_t = hpdcache_mem_req_t`).  B is
        // already in `parameters` if it was declared earlier, so resolve
        // the chain directly against that list.
        NodeId nameId = Data_type;
        while (nameId && fC->Type(nameId) != VObjectType::slStringConst)
          nameId = fC->Child(nameId);
        if (nameId) {
          const std::string_view refName = fC->SymName(nameId);
          for (UHDM::any* prev : *parameters) {
            if (prev == p) continue;
            if (prev->UhdmType() != UHDM::uhdmtype_parameter) continue;
            if (prev->VpiName() != refName) continue;
            if (UHDM::ref_typespec* prt =
                    ((UHDM::type_parameter*)prev)->Typespec())
              borrowed_tps = prt->Actual_typespec();
            break;
          }
        }
      }
      if (tps || borrowed_tps) {
        if (p->Typespec() == nullptr) {
          ref_typespec* tpsRef = s.MakeRef_typespec();
          tpsRef->VpiParent(p);
          p->Typespec(tpsRef);
        }
        // A borrowed typespec still BELONGS to the parameter it was declared
        // on — point at it without re-parenting, or the original loses its
        // owner and the chain breaks in the other direction.
        p->Typespec()->Actual_typespec(tps ? tps : borrowed_tps);
        if (tps) tps->VpiParent(p);
      }
      if (localParam) {
        p->VpiLocalParam(true);
      }
      parameters->push_back(p);
      Parameter* param = new Parameter(fC, Identifier, fC->SymName(Identifier),
                                       Constant_param_expression, port_param);
      param->setTypeParam();
      param->setUhdmParam(p);
      component->insertParameter(param);
      Param_assignment = fC->Sibling(Param_assignment);
    }
  } else {
    // Regular param
    NodeId Data_type_or_implicit;
    NodeId List_of_param_assignments;
    if (fC->Type(nodeId) == VObjectType::paList_of_param_assignments ||
        fC->Type(nodeId) == VObjectType::paList_of_specparam_assignments) {
      List_of_param_assignments = nodeId;
    } else {
      Data_type_or_implicit = fC->Child(nodeId);
      List_of_param_assignments = fC->Sibling(Data_type_or_implicit);
    }

    NodeId Param_assignment = fC->Child(List_of_param_assignments);
    while (Param_assignment) {
      UHDM::typespec* ts = nullptr;
      if (Data_type_or_implicit) {
        ts = compileTypespec(component, fC, fC->Child(Data_type_or_implicit),
                             compileDesign, reduce, nullptr, instance, false);
      }
      bool isSigned = false;
      NodeId Data_type = fC->Child(Data_type_or_implicit);
      VObjectType the_type = fC->Type(Data_type);
      if (the_type == VObjectType::paData_type) {
        Data_type = fC->Child(Data_type);
        NodeId Signage = fC->Sibling(Data_type);
        VObjectType type = fC->Type(Data_type);
        if (type == VObjectType::paIntegerAtomType_Byte ||
            type == VObjectType::paIntegerAtomType_Int ||
            type == VObjectType::paIntegerAtomType_Integer ||
            type == VObjectType::paIntegerAtomType_LongInt ||
            type == VObjectType::paIntegerAtomType_Shortint ||
            type == VObjectType::paReal_number) {
          isSigned = true;
        }
        if (fC->Type(Signage) == VObjectType::paSigning_Signed) isSigned = true;
        if (fC->Type(Signage) == VObjectType::paSigning_Unsigned)
          isSigned = false;
      }

      bool isMultiDimension = isMultidimensional(ts, component);
      bool isDecreasing = isDecreasingRange(ts, component);

      NodeId name = fC->Child(Param_assignment);
      NodeId value = fC->Sibling(name);

      UHDM::parameter* param = s.MakeParameter();
      Parameter* p =
          new Parameter(fC, name, fC->SymName(name),
                        fC->Child(Data_type_or_implicit), port_param);

      // Unpacked dimensions
      if (fC->Type(value) == VObjectType::paUnpacked_dimension) {
        int32_t unpackedSize;
        std::vector<UHDM::range*>* unpackedDimensions =
            compileRanges(component, fC, value, compileDesign, reduce, param,
                          instance, unpackedSize, muteErrors);
        param->Ranges(unpackedDimensions);
        param->VpiSize(unpackedSize);
        array_typespec* atps = s.MakeArray_typespec();
        ref_typespec* tsRef = s.MakeRef_typespec();
        tsRef->VpiParent(atps);
        tsRef->Actual_typespec(ts);
        atps->Elem_typespec(tsRef);
        ref_typespec* atpsRef = s.MakeRef_typespec();
        atpsRef->VpiParent(param);
        atpsRef->Actual_typespec(atps);
        param->Typespec(atpsRef);
        p->setTypespec(atps);
        fC->populateCoreMembers(Data_type_or_implicit,
                                value ? value : Data_type_or_implicit, atps);
        atps->Ranges(unpackedDimensions);
        while (fC->Type(value) == VObjectType::paUnpacked_dimension) {
          value = fC->Sibling(value);
        }
        ts = atps;
        isMultiDimension = true;
      }

      const std::string_view the_name = fC->SymName(name);
      NodeId actual_value = value;

      if ((valuedcomponenti_cast<Package*>(component) ||
           valuedcomponenti_cast<FileContent*>(component)) &&
          (instance == nullptr)) {
        if (!isMultiDimension) {
          // Check the RHS, we don't want to
          NodeId pattAssign = fC->sl_collect(
              actual_value, VObjectType::paConstant_concatenation);
          if (pattAssign != InvalidNodeId) {
            // A concatenation assigned to a PACKED parameter
            // (`localparam logic [31:0] IDCODE = {VER, PART, 4'h1, MFR,
            // 1'b1}`) is an ordinary constant and must fold here: left as a
            // "complex" operation it is cloned into every module that
            // reads `pkg::IDCODE`, where the operand names are re-bound in
            // THAT module's scope and resolve to nothing -- egret's rv_dm
            // IdcodeValue reached the JTAG TAP as 0.  Only an unpacked /
            // array target keeps the pattern-like treatment below.
            // ...but only an honest concatenation.  Keep the complex
            // treatment when an operand is an x/z/? literal
            // (`{25'h?, OPCODE}` is a casez mask whose don't-care bits a
            // folded constant would turn into 0s) or when the "concat" is
            // really a mis-parsed cast assignment pattern
            // (`int'{default: 1}`), which has no constant to fold to.
            bool foldable = true;
            for (NodeId lit :
                 fC->sl_collect_all(actual_value, VObjectType::slIntConst)) {
              const std::string_view txt = fC->SymName(lit);
              if (txt.find_first_of("xXzZ?") != std::string_view::npos) {
                foldable = false;
                break;
              }
            }
            if (foldable &&
                (fC->sl_collect(actual_value,
                                VObjectType::paAssignment_pattern) !=
                     InvalidNodeId ||
                 fC->sl_collect(actual_value,
                                VObjectType::paArray_member_label) !=
                     InvalidNodeId ||
                 fC->sl_collect(actual_value, VObjectType::paDEFAULT) !=
                     InvalidNodeId))
              foldable = false;
            bool packedTarget = false;
            if (foldable && ts) {
              switch (ts->UhdmType()) {
                case UHDM::uhdmlogic_typespec:
                case UHDM::uhdmbit_typespec:
                case UHDM::uhdmint_typespec:
                case UHDM::uhdminteger_typespec:
                case UHDM::uhdmbyte_typespec:
                case UHDM::uhdmshort_int_typespec:
                case UHDM::uhdmlong_int_typespec:
                  packedTarget = true;
                  break;
                default:
                  break;
              }
            }
            if (!packedTarget && !compileDesign->getCompiler()
                                      ->getCommandLineParser()
                                      ->reportNonSynthesizable()) {
              // More constant pushing with Synth option on
              isMultiDimension = true;
            }
          }
        }
        UHDM::any* expr = compileExpression(
            component, fC, actual_value, compileDesign,
            isMultiDimension ? Reduce::No : reduce, param, nullptr);
        UHDM::UHDM_OBJECT_TYPE exprtype =
            expr ? expr->UhdmType() : UHDM::uhdmconstant;
        if (expr) {
          expr = defaultPatternAssignment(ts, expr, component, compileDesign,
                                          instance);
          exprtype = expr->UhdmType();
        }
        if (expr && exprtype == UHDM::uhdmarray_expr) {
          component->setComplexValue(the_name, (UHDM::expr*)expr);
        } else if (expr && exprtype == UHDM::uhdmconstant) {
          UHDM::constant* c = (UHDM::constant*)expr;
          if (c->Typespec() == nullptr) {
            ref_typespec* tsRef = s.MakeRef_typespec();
            tsRef->VpiParent(c);
            tsRef->Actual_typespec(ts);
            c->Typespec(tsRef);
          }
          int32_t size = c->VpiSize();
          if (ts) {
            bool invalidValue = false;
            int32_t sizetmp =
                Bits(ts, invalidValue, component, compileDesign, Reduce::Yes,
                     instance, fC->getFileId(), fC->Line(actual_value), false);
            if (!invalidValue) size = sizetmp;
          }
          adjustSize(ts, component, compileDesign, instance, c);
          // A value wider than 64 bits must NOT enter the Value store: the
          // StValue accessors convert through strtoull/strtoll, which
          // SATURATE, so a 96-bit function-computed struct parameter read
          // back through getValueUL() becomes 0xFFFF...F and every member
          // select of it folds to stamped garbage
          // (param_nested_struct_field_width's SID_W).  The constant stays
          // on the parameter/param_assign for the UHDM-level evaluator.
          if (size <= 64) {
            Value* val = m_exprBuilder.fromVpiValue(c->VpiValue(), size);
            component->setValue(the_name, val, m_exprBuilder);
          }
        } else if (expr && (reduce == Reduce::Yes) && (!isMultiDimension)) {
          UHDM::expr* the_expr = (UHDM::expr*)expr;
          if (the_expr->Typespec() == nullptr) {
            ref_typespec* tsRef = s.MakeRef_typespec();
            tsRef->VpiParent(the_expr);
            tsRef->Actual_typespec(ts);
            the_expr->Typespec(tsRef);
          }
          ExprEval expr_eval(the_expr, instance, fC->getFileId(),
                             fC->Line(name), nullptr);
          component->scheduleParamExprEval(the_name, expr_eval);
        } else if (expr && ((exprtype == uhdmoperation) ||
                            (exprtype == uhdmfunc_call) ||
                            (exprtype == uhdmsys_func_call))) {
          component->setComplexValue(the_name, (UHDM::expr*)expr);
          UHDM::expr* the_expr = (UHDM::expr*)expr;
          if (the_expr->Typespec() == nullptr) {
            ref_typespec* tsRef = s.MakeRef_typespec();
            tsRef->VpiParent(the_expr);
            tsRef->Actual_typespec(ts);
            the_expr->Typespec(tsRef);
          }
          if (isDecreasing && (expr->UhdmType() == uhdmoperation)) {
            operation* op = (operation*)expr;
            int32_t optype = op->VpiOpType();
            if (optype == vpiAssignmentPatternOp || optype == vpiConcatOp) {
              VectorOfany* operands = op->Operands();
              if (operands && !operands->empty()) {
                if ((*operands)[0]->UhdmType() == uhdmref_obj) {
                  op->VpiReordered(true);
                  std::reverse(operands->begin(), operands->end());
                }
              }
            }
          }
        } else if (Value* val = m_exprBuilder.evalExpr(
                       fC, actual_value,
                       component)) {  // This call to create an error
          component->setValue(the_name, val, m_exprBuilder);
        }
      }
      p->setUhdmParam(param);
      p->setTypespec(ts);
      if (isMultiDimension) p->setMultidimension();
      component->insertParameter(p);

      if (ts) {
        if (param->Typespec() == nullptr) {
          ref_typespec* tsRef = s.MakeRef_typespec();
          tsRef->VpiParent(param);
          param->Typespec(tsRef);
        }
        param->Typespec()->Actual_typespec(ts);
        ts->VpiParent(param);
        if (ts->UhdmType() == uhdmunsupported_typespec) {
          component->needLateTypedefBinding(param);
        }
      }
      param->VpiSigned(isSigned);
      fC->populateCoreMembers(name, name, param);
      param->VpiName(fC->SymName(name));

      if (localParam) {
        param->VpiLocalParam(true);
      }
      parameters->push_back(param);

      ParamAssign* assign =
          new ParamAssign(fC, name, value, isMultiDimension, port_param);
      UHDM::param_assign* param_assign = s.MakeParam_assign();
      assign->setUhdmParamAssign(param_assign);
      component->addParamAssign(assign);
      fC->populateCoreMembers(Param_assignment, Param_assignment, param_assign);
      param_assigns->push_back(param_assign);
      if (param) {
        param_assign->Lhs(param);
        param->VpiParent(param_assign);
      }

      if (value) {
        // Unelaborated parameters
        if ((valuedcomponenti_cast<Package*>(component) ||
             valuedcomponenti_cast<FileContent*>(component)) &&
            (instance == nullptr)) {
          expr* rhs =
              (expr*)compileExpression(component, fC, value, compileDesign,
                                       Reduce::No, param_assign, instance);
          rhs = (expr*)defaultPatternAssignment(ts, rhs, component,
                                                compileDesign, instance);
          UHDM::param_assign* param_assign = s.MakeParam_assign();
          fC->populateCoreMembers(Param_assignment, Param_assignment,
                                  param_assign);
          ElaboratorContext elaboratorContext(&s, false, true);
          any* pclone = UHDM::clone_tree(param, &elaboratorContext);
          param_assign->Lhs(pclone);
          if (rhs != nullptr) {
            rhs->VpiParent(param_assign);
            param_assign->Rhs(rhs);
          }
          UHDM::VectorOfparam_assign* param_assigns =
              component->getOrigParam_assigns();
          if (param_assigns == nullptr) {
            component->setOrigParam_assigns(s.MakeParam_assignVec());
            param_assigns = component->getOrigParam_assigns();
          }
          param_assigns->push_back(param_assign);
        }

        expr* rhs = (expr*)compileExpression(
            component, fC, value, compileDesign,
            isMultiDimension ? Reduce::No : reduce, param_assign, instance);
        if (reduce == Reduce::Yes) {
          rhs = (expr*)defaultPatternAssignment(ts, rhs, component,
                                                compileDesign, instance);
        }
        if (isDecreasing) {
          if (rhs->UhdmType() == uhdmoperation) {
            operation* op = (operation*)rhs;
            int32_t optype = op->VpiOpType();
            if (optype == vpiAssignmentPatternOp || optype == vpiConcatOp) {
              VectorOfany* operands = op->Operands();
              if (operands && !operands->empty()) {
                if ((*operands)[0]->UhdmType() == uhdmref_obj) {
                  op->VpiReordered(true);
                  std::reverse(operands->begin(), operands->end());
                }
              }
            }
          }
        }
        if (rhs && (rhs->UhdmType() == uhdmconstant)) {
          constant* c = (constant*)rhs;
          if (ts == nullptr) {
            switch (c->VpiConstType()) {
              case vpiRealConst: {
                ts = s.MakeReal_typespec();
                p->setTypespec(ts);
                if (param->Typespec() == nullptr) {
                  ref_typespec* tsRef = s.MakeRef_typespec();
                  tsRef->VpiParent(param);
                  param->Typespec(tsRef);
                }
                param->Typespec()->Actual_typespec(ts);
                break;
              }
              case vpiDecConst: {
                break;
              }
              case vpiIntConst: {
                int_typespec* its = s.MakeInt_typespec();
                its->VpiSigned(false);
                fC->populateCoreMembers(nodeId, nodeId, its);
                const std::string_view v = c->VpiValue();
                if (v.front() == '-') {
                  its->VpiSigned(true);
                }
                ts = its;
                p->setTypespec(ts);
                if (param->Typespec() == nullptr) {
                  ref_typespec* tsRef = s.MakeRef_typespec();
                  tsRef->VpiParent(param);
                  param->Typespec(tsRef);
                }
                param->Typespec()->Actual_typespec(ts);
                break;
              }
              case vpiHexConst:
              case vpiOctConst:
              case vpiBinaryConst: {
                int_typespec* its = s.MakeInt_typespec();
                its->VpiSigned(false);
                fC->populateCoreMembers(nodeId, nodeId, its);
                if (c->VpiSize() != -1) {  // Unsized
                  range* r = s.MakeRange();
                  constant* l = s.MakeConstant();
                  l->VpiValue("INT:" + std::to_string(c->VpiSize() - 1));
                  r->Left_expr(l);
                  constant* rv = s.MakeConstant();
                  rv->VpiValue(std::string("INT:0"));
                  r->Right_expr(rv);
                  r->VpiParent(its);
                  VectorOfrange* ranges = s.MakeRangeVec();
                  ranges->push_back(r);
                  its->Ranges(ranges);

                  ts = its;
                  p->setTypespec(ts);

                  if (param->Typespec() == nullptr) {
                    ref_typespec* tsRef = s.MakeRef_typespec();
                    tsRef->VpiParent(param);
                    param->Typespec(tsRef);
                  }
                  param->Typespec()->Actual_typespec(ts);
                }
                break;
              }
              case vpiUIntConst: {
                int_typespec* its = s.MakeInt_typespec();
                fC->populateCoreMembers(nodeId, nodeId, its);
                // An untyped parameter takes the type of its final value
                // (LRM 6.20.2).  An unbased unsized decimal (`5`, tagged
                // UINT with no size of its own) is a signed 32-bit integer
                // (5.7.1), so `A - B` with A = 5, B = 7 is -2; a based or
                // sized literal (`8'd5`, `'hF`) stays unsigned.
                const std::string_view deco = c->VpiDecompile();
                its->VpiSigned(!deco.empty() &&
                               deco.find('\'') == std::string_view::npos &&
                               (c->VpiSize() <= 0 || c->VpiSize() == 64));
                ts = its;
                p->setTypespec(ts);
                if (param->Typespec() == nullptr) {
                  ref_typespec* tsRef = s.MakeRef_typespec();
                  tsRef->VpiParent(param);
                  param->Typespec(tsRef);
                }
                param->Typespec()->Actual_typespec(ts);
                break;
              }
              case vpiStringConst: {
                ts = s.MakeString_typespec();
                p->setTypespec(ts);
                if (param->Typespec() == nullptr) {
                  ref_typespec* tsRef = s.MakeRef_typespec();
                  tsRef->VpiParent(param);
                  param->Typespec(tsRef);
                }
                param->Typespec()->Actual_typespec(ts);
                break;
              }
              default:
                break;
            }
          }
          if (reduce == Reduce::Yes)
            adjustSize(ts, component, compileDesign, instance, c);

          int32_t size = c->VpiSize();
          if (ts) {
            if (c->Typespec() == nullptr) {
              ref_typespec* tsRef = s.MakeRef_typespec();
              tsRef->VpiParent(c);
              c->Typespec(tsRef);
            }
            c->Typespec()->Actual_typespec(ts);

            if (reduce == Reduce::Yes) {
              bool invalidValue = false;
              int32_t sizetmp = Bits(ts, invalidValue, component, compileDesign,
                                     Reduce::Yes, instance, fC->getFileId(),
                                     fC->Line(actual_value), false);
              if (!invalidValue) size = sizetmp;
            }
          }
          if (rhs->Typespec() == nullptr) {
            ref_typespec* tsRef = s.MakeRef_typespec();
            tsRef->VpiParent(rhs);
            rhs->Typespec(tsRef);
            rhs->Typespec()->Actual_typespec(ts);
          }
          c->VpiSize(size);
        }
        param_assign->Rhs(rhs);
        if (rhs) {
          rhs->VpiParent(param_assign);
          if (rhs->UhdmType() == uhdmconstant) {
            constant* c = (constant*)rhs;
            param->VpiValue(c->VpiValue());
          }
        }
      }
      Param_assignment = fC->Sibling(Param_assignment);
    }
  }

  compileDesign->unlockSerializer();
  return true;
}

char flip(char c) { return (c == '0') ? '1' : '0'; }

std::string twosComplement(std::string_view bin) {
  int32_t n = bin.length();
  int32_t i;
  std::string ones, twos;
  for (i = 0; i < n; i++) ones += flip(bin[i]);
  twos = ones;
  for (i = n - 1; i >= 0; i--) {
    if (ones[i] == '1')
      twos[i] = '0';
    else {
      twos[i] = '1';
      break;
    }
  }
  if (i == -1) twos = '1' + twos;
  return twos;
}

UHDM::constant* CompileHelper::adjustSize(const UHDM::typespec* ts,
                                          DesignComponent* component,
                                          CompileDesign* compileDesign,
                                          ValuedComponentI* instance,
                                          UHDM::constant* c, bool uniquify,
                                          bool sizeMode) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  UHDM::constant* result = c;
  if (ts == nullptr) {
    return result;
  }
  FileSystem* const fileSystem = FileSystem::getInstance();
  int32_t orig_size = c->VpiSize();

  bool invalidValue = false;
  int32_t sizetmp =
      Bits(ts, invalidValue, component, compileDesign, Reduce::Yes, instance,
           fileSystem->toPathId(c->VpiFile(),
                                compileDesign->getCompiler()->getSymbolTable()),
           c->VpiLineNo(), sizeMode);

  int32_t size = orig_size;
  if (c->VpiConstType() != vpiDecConst) {
    if (!invalidValue) size = sizetmp;
  }
  bool signedLhs = false;
  if (ts->UhdmType() == uhdmint_typespec) {
    int_typespec* its = (int_typespec*)ts;
    signedLhs = its->VpiSigned();
  } else if (ts->UhdmType() == uhdmlogic_typespec) {
    logic_typespec* its = (logic_typespec*)ts;
    signedLhs = its->VpiSigned();
  } else if (ts->UhdmType() == uhdmbit_typespec) {
    bit_typespec* its = (bit_typespec*)ts;
    signedLhs = its->VpiSigned();
  }

  // A binary literal with x/z digits has no integer value and used to be
  // widened by vpiSize alone, turning `1'bx` into `32'bX` -- which by 5.7.1
  // is THIRTY-TWO x bits.  Into a wider integral target the literal keeps
  // its own width (its MSD x/z-extends to that width) and the rest is
  // ZERO-extended, unless the literal is signed: `parameter int P = 1'bx`
  // is `0…0x`, `4'bzzzz` is `0…0zzzz` (sv-tests number_test_10..14;
  // read_verilog agrees).  VpiConstType can still be unset here, so the
  // BIN: prefix is the test.
  if ((c->VpiConstType() == vpiBinaryConst || c->VpiConstType() == 0) &&
      orig_size > 0 && size > orig_size) {
    std::string_view sv = c->VpiValue();
    if (sv.size() > 4 && sv.substr(0, 4) == "BIN:" &&
        sv.find_first_of("xXzZ?") != std::string_view::npos) {
      std::string v(sv.substr(4));
      if (!v.empty() && v.size() <= (size_t)size) {
        const char msd = v[0];
        const bool xz = (msd == 'x' || msd == 'X' || msd == 'z' || msd == 'Z' ||
                         msd == '?');
        while ((int32_t)v.size() < orig_size)
          v.insert(v.begin(), xz ? msd : '0');
        std::string_view deco = c->VpiDecompile();
        size_t q = deco.find('\'');
        const bool lit_signed =
            (q != std::string_view::npos && q + 1 < deco.size() &&
             (deco[q + 1] == 's' || deco[q + 1] == 'S'));
        while ((int32_t)v.size() < size)
          v.insert(v.begin(), lit_signed ? v[0] : '0');
        if (uniquify) {
          UHDM::ElaboratorContext elaboratorContext(&s, false, true);
          c = (UHDM::constant*)UHDM::clone_tree(c, &elaboratorContext);
          result = c;
        }
        c->VpiValue("BIN:" + v);
        c->VpiDecompile(std::to_string(size) + "'b" + v);
        c->VpiConstType(vpiBinaryConst);
        c->VpiSize(size);
        return result;
      }
    }
  }

  // A signed sized literal widened into a wider target is sign-extended
  // (IEEE 1800-2017 5.7.1, 11.8.2): `logic [15:0] e = 12'shFFE` is 16'hFFFE,
  // not 16'h0FFE (#4977).  A binary literal into an `int` keeps the path
  // below, which already does it.
  // An unsized one (`'sh80000000`) is of 32 bits (5.7.1): `logic signed
  // [39:0] w = 'sh80000000` is 40'hFF80000000 (#5008).
  std::string_view litDeco = c->VpiDecompile();
  const size_t litQ = litDeco.find('\'');
  const bool unsizedLiteral = litQ == 0;
  const int32_t litSize = (orig_size > 0 && !unsizedLiteral)
                              ? orig_size
                              : (unsizedLiteral ? 32 : 0);
  if (litSize > 0 && litSize < 64 && size > litSize && size <= 64 &&
      !(c->VpiConstType() == vpiBinaryConst &&
        ts->UhdmType() == uhdmint_typespec)) {
    bool literalSigned = false;
    switch (c->VpiConstType()) {
      case vpiBinaryConst:
      case vpiHexConst:
      case vpiOctConst:
      case vpiDecConst: {
        literalSigned = litQ != std::string_view::npos &&
                        litQ + 1 < litDeco.size() &&
                        (litDeco[litQ + 1] == 's' || litDeco[litQ + 1] == 'S');
        break;
      }
      default:
        break;
    }
    if (literalSigned) {
      std::string_view digits = c->VpiValue();
      if (const size_t colon = digits.find(':');
          colon != std::string_view::npos)
        digits.remove_prefix(colon + 1);
      if (digits.find_first_of("xXzZ?") != std::string_view::npos)
        literalSigned = false;
    }
    if (literalSigned) {
      bool invalid = false;
      UHDM::ExprEval eval;
      const uint64_t bits = (uint64_t)eval.get_value(invalid, c);
      const uint64_t origMask = NumUtils::getMask(litSize);
      // An unsized literal whose digits do not fit in 32 bits is wider.
      if (unsizedLiteral && (bits & ~origMask)) invalid = true;
      if (!invalid && ((bits & origMask) >> (litSize - 1))) {
        const uint64_t ext = (bits | ~origMask) & NumUtils::getMask(size);
        // As the binary path below: an `int` typespec stamped on the literal
        // is unsigned when its target is.
        if (const ref_typespec* crt = c->Typespec()) {
          if (const int_typespec* its = crt->Actual_typespec<int_typespec>()) {
            if (!signedLhs) ((int_typespec*)its)->VpiSigned(false);
          }
        }
        if (uniquify) {
          UHDM::ElaboratorContext elaboratorContext(&s, false, true);
          c = (UHDM::constant*)UHDM::clone_tree(c, &elaboratorContext);
          result = c;
        }
        char hex[32];
        std::snprintf(hex, sizeof(hex), "%llX", (unsigned long long)ext);
        c->VpiValue(std::string("HEX:") + hex);
        c->VpiDecompile(std::to_string(size) + "'sh" + hex);
        c->VpiConstType(vpiHexConst);
        c->VpiSize(size);
        return result;
      }
    }
  }

  UHDM::ExprEval eval;
  int64_t val = eval.get_value(invalidValue, c);
  bool constantIsSigned = false;
  if (!invalidValue) {
    if (c->VpiConstType() == vpiUIntConst) {
      uint64_t mask = NumUtils::getMask(size);
      uint64_t uval = (uint64_t)val;
      uval = uval & mask;
      if (uniquify) {
        UHDM::ElaboratorContext elaboratorContext(&s, false, true);
        c = (UHDM::constant*)UHDM::clone_tree(c, &elaboratorContext);
        result = c;
      }
      c->VpiValue("UINT:" + std::to_string(uval));
      c->VpiDecompile(std::to_string(uval));
      c->VpiConstType(vpiUIntConst);
      c->VpiSize(size);
    } else if (c->VpiConstType() == vpiBinaryConst) {
      if (const ref_typespec* tstmp_rt = c->Typespec()) {
        if (const typespec* tstmp = tstmp_rt->Actual_typespec()) {
          if (tstmp->UhdmType() == uhdmint_typespec) {
            int_typespec* itps = (int_typespec*)tstmp;
            if (itps->VpiSigned()) {
              constantIsSigned = true;
            }
            if (!signedLhs) {
              itps->VpiSigned(false);
            }
          }
          ts = tstmp;
        }
      }
      // A literal's signedness is the LITERAL's own (`2'sb11` is signed,
      // `2'b11` is not), not that of the typespec stamped on it.  A constant
      // folded into a typed parameter carries the PARAMETER's typespec by
      // the time adjustSize sees it again (DesignElaboration attaches the
      // declared type after the first pass), so `parameter int P = 2'b11`
      // read its own `int` back as "the constant is signed" and
      // two's-complemented 3 into -1 (and `1'b1` into -1).  The decompile
      // keeps the base sigil for as long as the constant is still a literal;
      // once rewritten below it has none and the typespec remains the only
      // source.
      {
        std::string_view deco = c->VpiDecompile();
        size_t q = deco.find('\'');
        if (q != std::string_view::npos && q + 1 < deco.size()) {
          constantIsSigned = (deco[q + 1] == 's' || deco[q + 1] == 'S');
        }
      }
      if (ts) {
        UHDM_OBJECT_TYPE ttype = ts->UhdmType();
        if (ttype == uhdmlogic_typespec) {
          std::string_view v = c->VpiValue();
          v.remove_prefix(4);
          if (orig_size > size) {
            if (v.size() > ((uint32_t)(orig_size - size)))
              v.remove_prefix(orig_size - size);
            c->VpiValue("BIN:" + std::string(v));
            c->VpiDecompile(v);
            c->VpiConstType(vpiBinaryConst);
            c->VpiSize(size);
          }
        } else if (ttype == uhdmint_typespec) {
          if (constantIsSigned) {
            uint64_t msb = val & ((uint64_t)1 << (orig_size - 1));
            if (msb) {
              // 2's complement
              std::string v = std::string(c->VpiValue());
              v.erase(0, 4);
              bool emit_binary = false;
              if (signedLhs) {
                const std::string res = twosComplement(v);
                // Convert to int32_t
                val = std::strtoll(res.c_str(), nullptr, 2);
                val = -val;
              } else {
                if (size > orig_size) {
                  for (uint32_t i = 0; i < uint32_t(size - orig_size); i++) {
                    v += '1';
                  }
                  orig_size = size;
                }
                // `strtoll` saturates at LLONG_MAX when the binary string
                // exceeds 63 bits (e.g. `1'sb1` extended to 83 bits),
                // silently losing both the value and the sign.  For
                // size > 63, keep the constant in binary form so the
                // downstream consumer sees the correct bit pattern.
                if (size > 63) {
                  emit_binary = true;
                } else {
                  val = std::strtoll(v.c_str(), nullptr, 2);
                }
              }
              if (uniquify) {
                UHDM::ElaboratorContext elaboratorContext(&s, false, true);
                c = (UHDM::constant*)UHDM::clone_tree(c, &elaboratorContext);
                result = c;
              }
              if (emit_binary) {
                c->VpiValue("BIN:" + v);
                c->VpiDecompile(v);
                c->VpiConstType(vpiBinaryConst);
              } else {
                c->VpiValue("INT:" + std::to_string(val));
                c->VpiDecompile(std::to_string(val));
                c->VpiConstType(vpiIntConst);
              }
            } else if ((orig_size == 1) && (val == 1)) {
              uint64_t mask = NumUtils::getMask(size);
              if (uniquify) {
                UHDM::ElaboratorContext elaboratorContext(&s, false, true);
                c = (UHDM::constant*)UHDM::clone_tree(c, &elaboratorContext);
                result = c;
              }
              c->VpiValue("UINT:" + std::to_string(mask));
              c->VpiDecompile(std::to_string(mask));
              c->VpiConstType(vpiUIntConst);
            }
          } else {
            if ((orig_size == -1) && (val == 1)) {
              uint64_t mask = NumUtils::getMask(size);
              if (uniquify) {
                UHDM::ElaboratorContext elaboratorContext(&s, false, true);
                c = (UHDM::constant*)UHDM::clone_tree(c, &elaboratorContext);
                result = c;
              }
              c->VpiValue("UINT:" + std::to_string(mask));
              c->VpiDecompile(std::to_string(mask));
              c->VpiConstType(vpiUIntConst);
            }
          }
          c->VpiSize((orig_size < size) ? orig_size : size);
        }
      }
      if (orig_size == -1) {
        // '1, '0
        uint64_t uval = (uint64_t)val;
        if (uval == 1) {
          if (uniquify) {
            UHDM::ElaboratorContext elaboratorContext(&s, false, true);
            c = (UHDM::constant*)UHDM::clone_tree(c, &elaboratorContext);
            result = c;
          }
          if (size <= 64) {
            uint64_t mask = NumUtils::getMask(size);
            uval = mask;
            c->VpiValue("UINT:" + std::to_string(uval));
            c->VpiDecompile(std::to_string(uval));
            c->VpiConstType(vpiUIntConst);
          } else {
            std::string mask(size, '1');
            c->VpiValue("BIN:" + mask);
            c->VpiDecompile(mask);
            c->VpiConstType(vpiBinaryConst);
          }
        }
        c->VpiSize(size);
      }
    } else {
      c->VpiSize(size);
    }
  }

  return result;
}

UHDM::any* CompileHelper::compileTfCall(DesignComponent* component,
                                        const FileContent* fC,
                                        NodeId Tf_call_stmt,
                                        CompileDesign* compileDesign,
                                        any* pexpr) {
  UHDM::Serializer& s = compileDesign->getSerializer();

  NodeId dollar_or_string = fC->Child(Tf_call_stmt);
  VObjectType leaf_type = fC->Type(dollar_or_string);
  NodeId tfNameNode;
  UHDM::tf_call* call = nullptr;
  std::string name;
  if (leaf_type == VObjectType::paDollar_keyword) {
    // System call, AST is:
    // n<> u<28> t<Subroutine_call> p<29> c<17> l<3>
    //     n<> u<17> t<Dollar_keyword> p<28> s<18> l<3>
    //     n<display> u<18> t<StringConst> p<28> s<27> l<3>
    //     n<> u<27> t<List_of_arguments> p<28> c<22> l<3>

    tfNameNode = fC->Sibling(dollar_or_string);
    call = s.MakeSys_func_call();
    name.assign("$").append(fC->SymName(tfNameNode));
  } else if (leaf_type == VObjectType::paImplicit_class_handle) {
    return compileComplexFuncCall(component, fC, fC->Child(Tf_call_stmt),
                                  compileDesign, Reduce::No, pexpr, nullptr,
                                  false);
  } else if (leaf_type == VObjectType::paDollar_root_keyword) {
    NodeId Dollar_root_keyword = dollar_or_string;
    NodeId nameId = fC->Sibling(Dollar_root_keyword);
    name.assign("$root.").append(fC->SymName(nameId));
    nameId = fC->Sibling(nameId);
    tfNameNode = nameId;
    func_call* fcall = s.MakeFunc_call();
    while (nameId) {
      if (fC->Type(nameId) == VObjectType::slStringConst) {
        name.append(".").append(fC->SymName(nameId));
        tfNameNode = nameId;
      } else if (fC->Type(nameId) == VObjectType::paConstant_bit_select) {
        NodeId Constant_expresion = fC->Child(nameId);
        if (Constant_expresion) {
          if (expr* select =
                  (expr*)compileExpression(component, fC, Constant_expresion,
                                           compileDesign, Reduce::No, fcall)) {
            name.append("[").append(decompileHelper(select)).append("]");
          }
          tfNameNode = nameId;
        }
      } else {
        break;
      }
      nameId = fC->Sibling(nameId);
    }
    fcall->VpiName(name);
    fcall->VpiParent(pexpr);
    call = fcall;
  } else if (leaf_type == VObjectType::paSystem_task_names) {
    tfNameNode = dollar_or_string;
    call = s.MakeSys_func_call();
    name = fC->SymName(fC->Child(dollar_or_string));
  } else if (leaf_type == VObjectType::paImplicit_class_handle) {
    NodeId handle = fC->Child(dollar_or_string);
    if (fC->Type(handle) == VObjectType::paSuper_keyword ||
        fC->Type(handle) == VObjectType::paThis_keyword ||
        fC->Type(handle) == VObjectType::paThis_dot_super) {
      return (tf_call*)compileComplexFuncCall(
          component, fC, fC->Child(Tf_call_stmt), compileDesign, Reduce::No,
          pexpr, nullptr, false);
    } else if (fC->Type(handle) == VObjectType::paDollar_root_keyword) {
      name = "$root.";
      tfNameNode = fC->Sibling(dollar_or_string);
      call = s.MakeSys_func_call();
      name += fC->SymName(tfNameNode);
    }
  } else if (leaf_type == VObjectType::paClass_scope) {
    return (tf_call*)compileComplexFuncCall(
        component, fC, fC->Child(Tf_call_stmt), compileDesign, Reduce::No,
        pexpr, nullptr, false);
  } else {
    // User call, AST is:
    // n<> u<27> t<Subroutine_call> p<28> c<17> l<3>
    //     n<show> u<17> t<StringConst> p<27> s<26> l<3>
    //     n<> u<26> t<List_of_arguments> p<27> c<21> l<3>

    tfNameNode = dollar_or_string;
    name = fC->SymName(tfNameNode);
    NodeId Constant_bit_select = fC->Sibling(tfNameNode);
    while (fC->Type(Constant_bit_select) == VObjectType::paAttribute_instance) {
      Constant_bit_select = fC->Sibling(Constant_bit_select);
    }
    if (fC->Type(Constant_bit_select) == VObjectType::paConstant_bit_select) {
      tfNameNode = fC->Sibling(Constant_bit_select);
      method_func_call* fcall = s.MakeMethod_func_call();
      const std::string_view mname = fC->SymName(tfNameNode);
      fC->populateCoreMembers(tfNameNode, tfNameNode, fcall);
      fcall->VpiName(mname);
      fcall->VpiParent(pexpr);
      ref_obj* prefix = s.MakeRef_obj();
      prefix->VpiName(name);
      prefix->VpiParent(fcall);
      fC->populateCoreMembers(dollar_or_string, dollar_or_string, prefix);
      fcall->Prefix(prefix);
      call = fcall;
    }
    std::pair<task_func*, DesignComponent*> ret =
        getTaskFunc(name, component, compileDesign, nullptr, nullptr);
    task_func* tf = ret.first;
    if (tf) {
      if (tf->UhdmType() == uhdmfunction) {
        func_call* fcall = s.MakeFunc_call();
        fcall->Function(any_cast<function*>(tf));
        call = fcall;
      } else {
        task_call* tcall = s.MakeTask_call();
        tcall->Task(any_cast<task*>(tf));
        call = tcall;
      }
      call->VpiParent(pexpr);
    }
    if (call == nullptr) {
      LetStmt* letStmt = component->getLetStmt(name);
      // A `let` imported from a package (`import pkg::*;`, LRM 11.12).
      if (letStmt == nullptr) {
        for (Package* pack : component->getAccessPackages()) {
          if ((letStmt = pack->getLetStmt(name)) != nullptr) break;
        }
      }
      if (LetStmt* stmt = letStmt) {
        if (compileDesign->getCompiler()
                ->getCommandLineParser()
                ->getLetExprSubstitution()) {
          // Inline the let declaration: clone its expression and substitute
          // every reference to a formal with the matching actual -- by name
          // for `.x(a)`, by position otherwise.  The previous scheme
          // elaborated a throwaway module whose Param_assigns carried the
          // actuals, but the elaborator fills its parameter map from
          // Param_assigns only in mute-errors mode, so the formals stayed
          // unbound ref_objs and every reader saw three unknown signals
          // (sv-tests let_construct: `let op(x, y, z) = |((x | y) & z)`).
          NodeId argListNode = fC->Sibling(tfNameNode);
          std::map<std::string, any*, std::less<>> byName;
          std::vector<any*> byPos;
          if (argListNode && fC->Type(argListNode) != VObjectType::paSelect) {
            NodeId argumentNode = fC->Child(argListNode);
            while (argumentNode) {
              NodeId argument = argumentNode;
              if (fC->Type(argument) == VObjectType::paArgument)
                argument = fC->Child(argument);
              NodeId sibling = fC->Sibling(argument);
              if ((fC->Type(argument) == VObjectType::slStringConst) &&
                  (fC->Type(sibling) == VObjectType::paExpression)) {
                if (any* exp =
                        compileExpression(component, fC, sibling, compileDesign,
                                          Reduce::No, pexpr, nullptr, false))
                  byName.emplace(fC->SymName(argument), exp);
              } else if (any* exp = compileExpression(component, fC, argument,
                                                      compileDesign, Reduce::No,
                                                      pexpr, nullptr, false)) {
                byPos.push_back(exp);
              }
              argumentNode = fC->Sibling(argumentNode);
            }
          }
          std::map<std::string, any*, std::less<>> subst;
          if (const VectorOfseq_formal_decl* decls = stmt->Ios()) {
            for (uint32_t i = 0; i < decls->size(); i++) {
              const std::string_view fname = decls->at(i)->VpiName();
              auto it = byName.find(fname);
              if (it != byName.end())
                subst.emplace(fname, it->second);
              else if (i < byPos.size())
                subst.emplace(fname, byPos[i]);
            }
          }
          ElaboratorContext ctx(&s, false);
          any* body = UHDM::clone_tree((any*)stmt->Expr(), &ctx);
          std::function<any*(any*)> rewrite = [&](any* node) -> any* {
            if (node == nullptr) return node;
            if (node->UhdmType() == uhdmref_obj) {
              auto it = subst.find(node->VpiName());
              return (it != subst.end()) ? it->second : node;
            }
            if (node->UhdmType() == uhdmoperation) {
              operation* op = (operation*)node;
              if (op->Operands()) {
                for (auto& o : *op->Operands()) {
                  any* r = rewrite(o);
                  if (r != o) {
                    o = r;
                    if (r->VpiParent() == nullptr) r->VpiParent(op);
                  }
                }
              }
            } else if (tf_call* tfc = dynamic_cast<tf_call*>(node)) {
              if (tfc->Tf_call_args()) {
                for (auto& a : *tfc->Tf_call_args()) {
                  any* r = rewrite(a);
                  if (r != a) {
                    a = r;
                    if (r->VpiParent() == nullptr) r->VpiParent(tfc);
                  }
                }
              }
            }
            return node;
          };
          body = rewrite(body);
          if (body) body->VpiParent(pexpr);
          return body;
        } else {
          let_expr* let = s.MakeLet_expr();
          let->Let_decl((let_decl*)stmt->Decl());
          const_cast<let_decl*>(stmt->Decl())->VpiParent(let);
          NodeId argListNode = fC->Sibling(tfNameNode);
          if (VectorOfany* arguments = compileTfCallArguments(
                  component, fC, argListNode, compileDesign, Reduce::No, let,
                  nullptr, false)) {
            VectorOfexpr* exprs = s.MakeExprVec();
            let->Arguments(exprs);
            for (auto ex : *arguments) {
              exprs->push_back((expr*)ex);
            }
          }
          return let;
        }
      }
    }

    if (call == nullptr) {
      call = s.MakeFunc_call();
      call->VpiParent(pexpr);
    }
  }
  if (call->VpiName().empty()) call->VpiName(name);
  if (call->VpiLineNo() == 0) {
    fC->populateCoreMembers(Tf_call_stmt, Tf_call_stmt, call);
  }
  NodeId argListNode = fC->Sibling(tfNameNode);
  while (fC->Type(argListNode) == VObjectType::paAttribute_instance) {
    argListNode = fC->Sibling(argListNode);
  }

  if (VectorOfany* arguments =
          compileTfCallArguments(component, fC, argListNode, compileDesign,
                                 Reduce::No, call, nullptr, false)) {
    call->Tf_call_args(arguments);
  }

  return call;
}

UHDM::ref_obj* CompileHelper::classNewPrefix(const FileContent* fC,
                                             NodeId classScope,
                                             UHDM::any* parent,
                                             CompileDesign* compileDesign) {
  NodeId classType = fC->Child(classScope);
  NodeId name = classType ? fC->Child(classType) : InvalidNodeId;
  if (!name) return nullptr;
  UHDM::Serializer& s = compileDesign->getSerializer();
  UHDM::ref_obj* ref = s.MakeRef_obj();
  ref->VpiName(fC->SymName(name));
  ref->VpiParent(parent);
  fC->populateCoreMembers(classType, classType, ref);
  return ref;
}

VectorOfany* CompileHelper::compileTfCallArguments(
    DesignComponent* component, const FileContent* fC, NodeId Arg_list_node,
    CompileDesign* compileDesign, Reduce reduce, UHDM::any* call,
    ValuedComponentI* instance, bool muteErrors) {
  FileSystem* const fileSystem = FileSystem::getInstance();
  UHDM::Serializer& s = compileDesign->getSerializer();
  if (fC->Type(Arg_list_node) == VObjectType::paSelect) {
    // Task or func call with no argument, not even ()
    return nullptr;
  }
  if (fC->Type(Arg_list_node) == VObjectType::paData_type) {
    // A data type argument (`$bits(logic [N-1:0])`, `$high(bit [W:0])`) is
    // one operand, a typespec: its keyword and packed dimensions are not
    // expressions.
    UHDM::typespec* ts = compileTypespec(component, fC, Arg_list_node,
                                         compileDesign, reduce, call, instance,
                                         /*isVariable=*/false);
    if (ts == nullptr) return nullptr;
    UHDM::ref_typespec* operand = s.MakeRef_typespec();
    operand->VpiParent(call);
    operand->Actual_typespec(ts);
    fC->populateCoreMembers(Arg_list_node, Arg_list_node, operand);
    VectorOfany* arguments = s.MakeAnyVec();
    arguments->push_back(operand);
    return arguments;
  }
  NodeId argumentNode = fC->Child(Arg_list_node);
  if (!argumentNode) return nullptr;
  VectorOfio_decl* io_decls = nullptr;
  if (const func_call* tf = any_cast<func_call*>(call)) {
    const function* func = tf->Function();
    if (func) io_decls = func->Io_decls();
  } else if (const task_call* tf = any_cast<task_call*>(call)) {
    const task* task = tf->Task();
    if (task) io_decls = task->Io_decls();
  }
  VectorOfany* arguments = s.MakeAnyVec();
  std::map<std::string, any*, std::less<>> args;
  std::vector<any*> argOrder;
  // The grammar records an Argument node only for a slot that FOLLOWS a
  // comma, or for a non-empty first slot: an empty FIRST argument
  // (`f( , b)`, `f(,)`) leaves no node, and the list then starts at that
  // first comma rather than at its first Argument.  Restore the slot so the
  // remaining arguments keep their positions (LRM 13.5.3).
  if (fC->Type(argumentNode) == VObjectType::paArgument &&
      (fC->Line(argumentNode) != fC->Line(Arg_list_node) ||
       fC->Column(argumentNode) != fC->Column(Arg_list_node))) {
    constant* c = s.MakeConstant();
    c->VpiValue("INT:0");
    c->VpiDecompile("0");
    c->VpiSize(64);
    c->VpiConstType(vpiIntConst);
    fC->populateCoreMembers(Arg_list_node, Arg_list_node, c);
    c->VpiEndLineNo(c->VpiLineNo());
    c->VpiEndColumnNo(c->VpiColumnNo());
    c->VpiParent(call);
    arguments->push_back(c);
  }
  while (argumentNode) {
    NodeId argument = argumentNode;
    if (fC->Type(argument) == VObjectType::paArgument) {
      argument = fC->Child(argument);
    }
    NodeId sibling = fC->Sibling(argument);
    NodeId Expression;
    if ((fC->Type(argument) == VObjectType::slStringConst) &&
        (fC->Type(sibling) == VObjectType::paExpression)) {
      // arg by name
      Expression = sibling;
      UHDM::any* exp =
          compileExpression(component, fC, Expression, compileDesign, reduce,
                            call, instance, muteErrors);
      if (exp) {
        if (exp->VpiParent() == nullptr) exp->VpiParent(call);
        args.emplace(fC->SymName(argument), exp);
        argOrder.push_back(exp);
      }
      argumentNode = fC->Sibling(argumentNode);
    } else if (((fC->Type(argument) == VObjectType::paUnary_Tilda) ||
                (fC->Type(argument) == VObjectType::paUnary_Not)) &&
               (fC->Type(sibling) == VObjectType::paExpression)) {
      // arg by position
      Expression = argument;
      UHDM::any* exp =
          compileExpression(component, fC, Expression, compileDesign, reduce,
                            call, instance, muteErrors);
      if (exp) {
        if (exp->VpiParent() == nullptr) exp->VpiParent(call);
        arguments->push_back(exp);
      }
      argumentNode = fC->Sibling(argumentNode);
    } else {
      // arg by position
      Expression = argument;
      if (Expression) {
        UHDM::any* exp =
            compileExpression(component, fC, Expression, compileDesign, reduce,
                              call, instance, muteErrors);
        if (exp) {
          arguments->push_back(exp);
          if (exp->VpiParent() == nullptr) exp->VpiParent(call);
        }
      } else {
        constant* c = s.MakeConstant();
        c->VpiValue("INT:0");
        c->VpiDecompile("0");
        c->VpiSize(64);
        c->VpiConstType(vpiIntConst);
        fC->populateCoreMembers(argumentNode, argumentNode, c);
        arguments->push_back(c);
      }
    }
    argumentNode = fC->Sibling(argumentNode);
  }
  if (NodeId clocking = fC->Sibling(Arg_list_node)) {
    if (fC->Type(clocking) == VObjectType::paClocking_event) {
      UHDM::any* exp = compileExpression(component, fC, clocking, compileDesign,
                                         reduce, call, instance, muteErrors);
      if (exp) {
        arguments->push_back(exp);
        if (exp->VpiParent() == nullptr) exp->VpiParent(call);
      }
    }
  }
  if (!args.empty()) {
    if (io_decls) {
      // Positional arguments come first (LRM 13.5.4) and already fill the
      // leading formals: `f(a, .y(b))` binds `a` to the first formal, so the
      // named ones are matched against the formals AFTER them only.
      const size_t npositional = arguments->size();
      size_t index = 0;
      for (io_decl* decl : *io_decls) {
        if (index++ < npositional) continue;
        const std::string_view name = decl->VpiName();
        std::map<std::string, any*>::iterator itr = args.find(name);
        if (itr != args.end()) {
          arguments->push_back((*itr).second);
        } else {
          constant* c = s.MakeConstant();
          c->VpiFile(fileSystem->toPath(fC->getFileId()));
          c->VpiValue("INT:0");
          c->VpiDecompile("0");
          c->VpiSize(64);
          c->VpiConstType(vpiIntConst);
          arguments->push_back(c);
        }
      }
    } else {
      for (any* exp : argOrder) {
        arguments->push_back(exp);
      }
    }
  }

  return arguments;
}

UHDM::assignment* CompileHelper::compileBlockingAssignment(
    DesignComponent* component, const FileContent* fC,
    NodeId Operator_assignment, bool blocking, CompileDesign* compileDesign,
    UHDM::any* pstmt, ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  NodeId Variable_lvalue;
  if (fC->Type(Operator_assignment) == VObjectType::paVariable_lvalue) {
    Variable_lvalue = Operator_assignment;
  } else if (fC->Type(Operator_assignment) == VObjectType::slStringConst) {
    Variable_lvalue = Operator_assignment;
  } else {
    Variable_lvalue = fC->Child(Operator_assignment);
  }
  assignment* assign = s.MakeAssignment();
  UHDM::expr* lhs_rf = nullptr;
  UHDM::any* rhs_rf = nullptr;
  NodeId Delay_or_event_control;
  NodeId AssignOp_Assign;
  if (fC->Type(Variable_lvalue) == VObjectType::paHierarchical_identifier ||
      fC->Type(Variable_lvalue) == VObjectType::slStringConst) {
    NodeId Variable_lvalue = Operator_assignment;
    Delay_or_event_control = fC->Sibling(Variable_lvalue);
    NodeId Expression = fC->Sibling(Delay_or_event_control);
    lhs_rf = any_cast<expr*>(compileExpression(component, fC, Variable_lvalue,
                                               compileDesign, Reduce::No,
                                               assign, instance));
    AssignOp_Assign = InvalidNodeId;
    if (fC->Type(Delay_or_event_control) == VObjectType::paDynamic_array_new) {
      method_func_call* fcall = s.MakeMethod_func_call();
      fC->populateCoreMembers(Delay_or_event_control, Delay_or_event_control,
                              fcall);
      fcall->VpiName("new");
      NodeId List_of_arguments = fC->Child(Delay_or_event_control);
      if (List_of_arguments) {
        if (VectorOfany* arguments = compileTfCallArguments(
                component, fC, Delay_or_event_control, compileDesign,
                Reduce::No, fcall, nullptr, false)) {
          fcall->Tf_call_args(arguments);
        }
      }
      Delay_or_event_control = InvalidNodeId;
      rhs_rf = fcall;
    } else {
      rhs_rf = compileExpression(component, fC, Expression, compileDesign,
                                 Reduce::No, assign, instance);
    }
  } else if (fC->Type(Variable_lvalue) == VObjectType::paVariable_lvalue) {
    AssignOp_Assign = fC->Sibling(Variable_lvalue);
    NodeId Hierarchical_identifier = fC->Child(Variable_lvalue);
    bool lhs_from_inner_hier = false;
    if (fC->Type(fC->Child(Hierarchical_identifier)) ==
        VObjectType::paHierarchical_identifier) {
      Hierarchical_identifier = fC->Child(Hierarchical_identifier);
      Hierarchical_identifier = fC->Child(Hierarchical_identifier);
      lhs_from_inner_hier = true;
    } else if (fC->Type(Hierarchical_identifier) !=
               VObjectType::paPs_or_hierarchical_identifier) {
      Hierarchical_identifier = Variable_lvalue;
    }

    lhs_rf = any_cast<expr*>(
        compileExpression(component, fC, Hierarchical_identifier, compileDesign,
                          Reduce::No, assign, instance));
    // A select trailing the LAST member of a hierarchical lvalue
    // (`d[i][j].field[k] = ...`) is a Select sibling of the
    // Ps_or_hierarchical_identifier, OUTSIDE the Hierarchical_identifier the
    // lhs was compiled from, so it was silently dropped.  Merge it into the
    // hier_path the same way compileContinuousAssignment does for
    // Constant_select: the trailing ref_obj member becomes an indexed
    // bit_select / var_select / part_select.  Only when the compile really
    // started inside the inner Hierarchical_identifier — for the flat
    // `s.field[k]` shape the member name itself lives in the Select and the
    // normal hier_path builder already consumed the whole chain — and only
    // when the Select carries pure selects (a StringConst inside it is a
    // mid-path member name this merge cannot represent).
    if (lhs_from_inner_hier) {
      NodeId Ps_or_hier = fC->Child(Variable_lvalue);
      if ((fC->Type(Ps_or_hier) ==
           VObjectType::paPs_or_hierarchical_identifier) &&
          (lhs_rf != nullptr) && (lhs_rf->UhdmType() == uhdmhier_path)) {
        NodeId Select = fC->Sibling(Ps_or_hier);
        bool pure_selects =
            (fC->Type(Select) == VObjectType::paSelect) && fC->Child(Select);
        for (NodeId sc = fC->Child(Select); pure_selects && sc;
             sc = fC->Sibling(sc)) {
          if (fC->Type(sc) != VObjectType::paBit_select &&
              fC->Type(sc) != VObjectType::paPart_select_range &&
              fC->Type(sc) != VObjectType::paConstant_part_select_range)
            pure_selects = false;
        }
        if (pure_selects) {
          if (UHDM::any* sel = compileSelectExpression(
                  component, fC, fC->Child(Select), "", compileDesign,
                  Reduce::No, lhs_rf, instance, false)) {
            hier_path* path = (hier_path*)lhs_rf;
            any* last = path->Path_elems()->back();
            if (last->UhdmType() == uhdmref_obj &&
                sel->UhdmType() == uhdmbit_select) {
              ref_obj* last_ro = (ref_obj*)last;
              bit_select* sel_bs = (bit_select*)sel;
              path->Path_elems()->pop_back();
              sel_bs->VpiName(last->VpiName());
              sel_bs->VpiFullName(
                  StrCat(last_ro->VpiFullName(), decompileHelper(sel)));
            }
            path->Path_elems()->push_back(sel);
            sel->VpiParent(path);
            std::string path_name(path->VpiName());
            path_name += decompileHelper(sel);
            path->VpiName(path_name);
            path->VpiFullName(path_name);
          }
        }
      }
    }
    NodeId Expression;
    if (fC->Type(AssignOp_Assign) == VObjectType::paExpression) {
      Expression = AssignOp_Assign;
      AssignOp_Assign = InvalidNodeId;
    } else if (fC->Type(AssignOp_Assign) ==
               VObjectType::paDelay_or_event_control) {
      Delay_or_event_control = AssignOp_Assign;
      Expression = fC->Sibling(AssignOp_Assign);
      AssignOp_Assign = InvalidNodeId;
    } else {
      Expression = fC->Sibling(AssignOp_Assign);
    }
    rhs_rf = compileExpression(component, fC, Expression, compileDesign,
                               Reduce::No, assign, instance);
  } else if (fC->Type(Operator_assignment) ==
             VObjectType::paHierarchical_identifier) {
    //  = new ...
    NodeId Hierarchical_identifier = Operator_assignment;
    NodeId Select = fC->Sibling(Hierarchical_identifier);
    NodeId Class_new = fC->Sibling(Select);
    NodeId List_of_arguments = fC->Child(Class_new);
    lhs_rf = any_cast<expr*>(
        compileExpression(component, fC, Hierarchical_identifier, compileDesign,
                          Reduce::No, assign, instance));
    method_func_call* fcall = s.MakeMethod_func_call();
    fcall->VpiName("new");
    fcall->VpiParent(assign);
    // `C::new`: the class scope names the class to construct; it is not a
    // constructor argument.
    if (fC->Type(List_of_arguments) == VObjectType::paClass_scope) {
      if (ref_obj* prefix =
              classNewPrefix(fC, List_of_arguments, fcall, compileDesign))
        fcall->Prefix(prefix);
      List_of_arguments = fC->Sibling(List_of_arguments);
    }
    fC->populateCoreMembers(Hierarchical_identifier, Hierarchical_identifier,
                            fcall);
    if (List_of_arguments) {
      if (VectorOfany* arguments = compileTfCallArguments(
              component, fC, List_of_arguments, compileDesign, Reduce::No,
              fcall, nullptr, false)) {
        fcall->Tf_call_args(arguments);
      }
    }

    rhs_rf = fcall;
  }

  if (Delay_or_event_control &&
      (fC->Type(Delay_or_event_control) != VObjectType::paSelect)) {
    UHDM::delay_control* delay_control = s.MakeDelay_control();
    assign->Delay_control(delay_control);
    delay_control->VpiParent(assign);
    NodeId Delay_control = fC->Child(Delay_or_event_control);
    NodeId IntConst = fC->Child(Delay_control);
    const std::string_view value = fC->SymName(IntConst);
    delay_control->VpiDelay(value);
    fC->populateCoreMembers(fC->Child(Delay_control), fC->Child(Delay_control),
                            delay_control);
  }
  if (AssignOp_Assign)
    assign->VpiOpType(UhdmWriter::getVpiOpType(fC->Type(AssignOp_Assign)));
  else
    assign->VpiOpType(vpiAssignmentOp);
  if (blocking) assign->VpiBlocking(true);
  assign->Lhs(lhs_rf);
  assign->Rhs(rhs_rf);
  return assign;
}

void CompileHelper::setParentNoOverride(any* obj, any* parent) {
  if (obj) {
    if (!obj->VpiParent()) {
      obj->VpiParent(parent);
    } else if (obj->VpiParent()->UhdmType() == uhdmref_obj) {
      const_cast<any*>(obj->VpiParent())->VpiParent(parent);
    }
  }
}

UHDM::array_var* CompileHelper::compileArrayVar(DesignComponent* component,
                                                const FileContent* fC,
                                                NodeId varId,
                                                CompileDesign* compileDesign,
                                                UHDM::any* pexpr,
                                                ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  array_var* result = s.MakeArray_var();

  return result;
}

std::vector<UHDM::attribute*>* CompileHelper::compileAttributes(
    DesignComponent* component, const FileContent* fC, NodeId nodeId,
    CompileDesign* compileDesign, UHDM::any* pexpr) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  std::vector<UHDM::attribute*>* results = nullptr;
  if (fC->Type(nodeId) == VObjectType::paAttribute_instance) {
    results = s.MakeAttributeVec();
    while (fC->Type(nodeId) == VObjectType::paAttribute_instance) {
      NodeId Attr_spec = fC->Child(nodeId);
      while (fC->Type(Attr_spec) == VObjectType::paAttr_spec) {
        UHDM::attribute* attribute = s.MakeAttribute();
        NodeId Attr_name = fC->Child(Attr_spec);
        const std::string_view name = fC->SymName(fC->Child(Attr_name));
        attribute->VpiName(name);
        attribute->VpiParent(pexpr);
        fC->populateCoreMembers(Attr_spec, Attr_spec, attribute);
        results->push_back(attribute);
        if (NodeId Constant_expression = fC->Sibling(Attr_name)) {
          if (UHDM::expr* expr = (UHDM::expr*)compileExpression(
                  component, fC, Constant_expression, compileDesign, Reduce::No,
                  attribute)) {
            attribute->VpiValue(expr->VpiValue());
          }
        }
        Attr_spec = fC->Sibling(Attr_spec);
      }
      nodeId = fC->Sibling(nodeId);
    }
  }
  return results;
}

UHDM::clocking_block* CompileHelper::compileClockingBlock(
    DesignComponent* component, const FileContent* fC, NodeId nodeId,
    CompileDesign* compileDesign, UHDM::any* pstmt,
    ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  UHDM::clocking_block* cblock = s.MakeClocking_block();

  NodeId clocking_block_type = fC->Child(nodeId);
  NodeId clocking_block_name;
  std::string name;
  if (fC->Type(clocking_block_type) == VObjectType::paDEFAULT) {
  } else if (fC->Type(clocking_block_type) == VObjectType::paGLOBAL) {
  } else if (fC->Type(clocking_block_type) == VObjectType::slStringConst) {
    clocking_block_name = clocking_block_type;
  }
  NodeId clocking_event = fC->Sibling(clocking_block_type);
  if (fC->Type(clocking_event) == VObjectType::slStringConst) {
    clocking_block_name = clocking_event;
    clocking_event = fC->Sibling(clocking_block_name);
  }
  if (clocking_block_name)
    name = fC->SymName(clocking_block_name);
  else
    name = "unnamed_clocking_block";
  cblock->VpiName(name);
  fC->populateCoreMembers(nodeId, nodeId, cblock);
  event_control* ctrl = compileClocking_event(component, fC, clocking_event,
                                              compileDesign, cblock, instance);
  cblock->Clocking_event(ctrl);
  NodeId clocking_item = fC->Sibling(clocking_event);
  while (clocking_item) {
    if (fC->Type(clocking_item) == VObjectType::paClocking_item) {
      NodeId item = fC->Child(clocking_item);
      VObjectType direction = fC->Type(item);
      UHDM::delay_control* dcInp = nullptr;
      UHDM::delay_control* dcOut = nullptr;
      int32_t inputEdge = 0;
      int32_t outputEdge = 0;
      if (direction == VObjectType::paDefaultSkew_IntputOutput) {
        NodeId Clocking_skew = fC->Child(item);
        if (Clocking_skew) {
          NodeId Edge = fC->Child(Clocking_skew);
          NodeId Skew = Clocking_skew;
          if (fC->Type(Edge) == VObjectType::paEdge_Negedge) {
            cblock->VpiInputEdge(vpiNegedge);
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Posedge) {
            cblock->VpiInputEdge(vpiPosedge);
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Edge) {
            cblock->VpiInputEdge(vpiAnyEdge);
            Skew = fC->Sibling(Edge);
          }
          if (Skew) {
            UHDM::delay_control* dc = (delay_control*)compileDelayControl(
                component, fC, Skew, compileDesign, cblock, instance);
            cblock->Input_skew(dc);
          }
          Clocking_skew = fC->Sibling(Clocking_skew);
          if (Clocking_skew) {
            NodeId Edge = fC->Child(Clocking_skew);
            NodeId Skew = Clocking_skew;
            if (fC->Type(Edge) == VObjectType::paEdge_Negedge) {
              cblock->VpiOutputEdge(vpiNegedge);
              Skew = fC->Sibling(Edge);
            } else if (fC->Type(Edge) == VObjectType::paEdge_Posedge) {
              cblock->VpiOutputEdge(vpiPosedge);
              Skew = fC->Sibling(Edge);
            } else if (fC->Type(Edge) == VObjectType::paEdge_Edge) {
              cblock->VpiOutputEdge(vpiAnyEdge);
              Skew = fC->Sibling(Edge);
            }
            if (Skew) {
              UHDM::delay_control* dc = (delay_control*)compileDelayControl(
                  component, fC, Clocking_skew, compileDesign, cblock,
                  instance);
              cblock->Output_skew(dc);
            }
          }
        }
      }
      if (direction == VObjectType::paDefaultSkew_Intput) {
        NodeId Clocking_skew = fC->Child(item);
        if (Clocking_skew) {
          NodeId Edge = fC->Child(Clocking_skew);
          NodeId Skew = Clocking_skew;
          if (fC->Type(Edge) == VObjectType::paEdge_Negedge) {
            cblock->VpiInputEdge(vpiNegedge);
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Posedge) {
            cblock->VpiInputEdge(vpiPosedge);
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Edge) {
            cblock->VpiInputEdge(vpiAnyEdge);
            Skew = fC->Sibling(Edge);
          }
          if (Skew) {
            UHDM::delay_control* dc = (delay_control*)compileDelayControl(
                component, fC, Skew, compileDesign, cblock, instance);
            cblock->Input_skew(dc);
          }
        }
      }
      if (direction == VObjectType::paDefaultSkew_Output) {
        NodeId Clocking_skew = fC->Child(item);
        if (Clocking_skew) {
          NodeId Edge = fC->Child(Clocking_skew);
          NodeId Skew = Clocking_skew;
          if (fC->Type(Edge) == VObjectType::paEdge_Negedge) {
            cblock->VpiOutputEdge(vpiNegedge);
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Posedge) {
            cblock->VpiOutputEdge(vpiPosedge);
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Edge) {
            cblock->VpiOutputEdge(vpiAnyEdge);
            Skew = fC->Sibling(Edge);
          }
          if (Skew) {
            UHDM::delay_control* dc = (delay_control*)compileDelayControl(
                component, fC, Skew, compileDesign, cblock, instance);
            cblock->Output_skew(dc);
          }
        }
      } else if (direction == VObjectType::paClockingDir_Input) {
        NodeId Clocking_skew = fC->Child(item);
        if (Clocking_skew) {
          NodeId Edge = fC->Child(Clocking_skew);
          NodeId Skew = Clocking_skew;
          if (fC->Type(Edge) == VObjectType::paEdge_Negedge) {
            inputEdge = vpiNegedge;
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Posedge) {
            inputEdge = vpiPosedge;
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Edge) {
            inputEdge = vpiAnyEdge;
            Skew = fC->Sibling(Edge);
          }
          if (Skew) {
            dcInp = (delay_control*)compileDelayControl(
                component, fC, Skew, compileDesign, cblock, instance);
          }
        }
      } else if (direction == VObjectType::paClockingDir_Output) {
        NodeId Clocking_skew = fC->Child(item);
        if (Clocking_skew) {
          NodeId Edge = fC->Child(Clocking_skew);
          NodeId Skew = Clocking_skew;
          if (fC->Type(Edge) == VObjectType::paEdge_Negedge) {
            outputEdge = vpiNegedge;
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Posedge) {
            outputEdge = vpiPosedge;
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Edge) {
            outputEdge = vpiAnyEdge;
            Skew = fC->Sibling(Edge);
          }
          if (Skew) {
            dcOut = (delay_control*)compileDelayControl(
                component, fC, Skew, compileDesign, cblock, instance);
          }
        }
      } else if (direction == VObjectType::paClockingDir_InputOutput) {
        NodeId Clocking_skew = fC->Child(item);
        if (Clocking_skew) {
          NodeId Edge = fC->Child(Clocking_skew);
          NodeId Skew = Clocking_skew;
          if (fC->Type(Edge) == VObjectType::paEdge_Negedge) {
            inputEdge = vpiNegedge;
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Posedge) {
            inputEdge = vpiPosedge;
            Skew = fC->Sibling(Edge);
          } else if (fC->Type(Edge) == VObjectType::paEdge_Edge) {
            inputEdge = vpiAnyEdge;
            Skew = fC->Sibling(Edge);
          }
          if (Skew) {
            dcInp = (delay_control*)compileDelayControl(
                component, fC, Skew, compileDesign, cblock, instance);
          }

          Clocking_skew = fC->Sibling(Clocking_skew);
          if (Clocking_skew) {
            NodeId Edge = fC->Child(Clocking_skew);
            NodeId Skew = Clocking_skew;
            if (fC->Type(Edge) == VObjectType::paEdge_Negedge) {
              outputEdge = vpiNegedge;
              Skew = fC->Sibling(Edge);
            } else if (fC->Type(Edge) == VObjectType::paEdge_Posedge) {
              outputEdge = vpiPosedge;
              Skew = fC->Sibling(Edge);
            } else if (fC->Type(Edge) == VObjectType::paEdge_Edge) {
              outputEdge = vpiAnyEdge;
              Skew = fC->Sibling(Edge);
            }
            if (Skew) {
              dcOut = (delay_control*)compileDelayControl(
                  component, fC, Skew, compileDesign, cblock, instance);
            }
          }
        }
      } else if (direction == VObjectType::paClockingDir_Inout) {
        // No skew value
      }

      NodeId List_of_clocking_decl_assign = fC->Sibling(item);
      if (List_of_clocking_decl_assign) {
        NodeId Clocking_decl_assign = fC->Child(List_of_clocking_decl_assign);
        VectorOfclocking_io_decl* ios = cblock->Clocking_io_decls();
        if (ios == nullptr) {
          cblock->Clocking_io_decls(s.MakeClocking_io_declVec());
          ios = cblock->Clocking_io_decls();
        }

        while (Clocking_decl_assign) {
          NodeId Identifier = fC->Child(Clocking_decl_assign);
          NodeId Expr = fC->Sibling(Identifier);
          UHDM::clocking_io_decl* io = s.MakeClocking_io_decl();
          io->VpiInputEdge(inputEdge);
          io->VpiOutputEdge(outputEdge);
          io->VpiParent(cblock);
          fC->populateCoreMembers(Clocking_decl_assign, Clocking_decl_assign,
                                  io);
          if (Expr) {
            if (UHDM::expr* exp =
                    (expr*)compileExpression(component, fC, Expr, compileDesign,
                                             Reduce::No, io, instance)) {
              io->Expr(exp);
            }
          }
          ios->push_back(io);
          const std::string_view sigName = fC->SymName(Identifier);
          io->VpiName(sigName);
          if (direction == VObjectType::paClockingDir_Input) {
            io->Input_skew(dcInp);
            io->VpiDirection(vpiInput);
          } else if (direction == VObjectType::paClockingDir_Output) {
            io->Output_skew(dcOut);
            io->VpiDirection(vpiOutput);
          } else if (direction == VObjectType::paClockingDir_InputOutput) {
            io->Input_skew(dcInp);
            io->Output_skew(dcOut);
            io->VpiDirection(vpiOutput);
          } else if (direction == VObjectType::paClockingDir_Inout) {
            io->VpiDirection(vpiInout);
          }
          Clocking_decl_assign = fC->Sibling(Clocking_decl_assign);
        }
      }
    }
    clocking_item = fC->Sibling(clocking_item);
  }
  return cblock;
}

UHDM::event_control* CompileHelper::compileClocking_event(
    DesignComponent* component, const FileContent* fC, NodeId nodeId,
    CompileDesign* compileDesign, UHDM::any* pexpr,
    ValuedComponentI* instance) {
  UHDM::Serializer& s = compileDesign->getSerializer();
  event_control* ctrl = s.MakeEvent_control();
  ctrl->VpiParent(pexpr);
  fC->populateCoreMembers(nodeId, nodeId, ctrl);
  NodeId identifier = fC->Child(nodeId);
  if (UHDM::any* exp =
          compileExpression(component, fC, identifier, compileDesign,
                            Reduce::No, ctrl, instance)) {
    ctrl->VpiCondition(exp);
  }
  return ctrl;
}

bool CompileHelper::isSelected(const FileContent* fC,
                               NodeId ps_or_hierarchical_identifier) {
  NodeId Constant_select = fC->Sibling(ps_or_hierarchical_identifier);
  NodeId Constant_bit_select = fC->Child(Constant_select);
  NodeId Constant_expression = fC->Child(Constant_bit_select);
  NodeId Constant_part_select_range = fC->Sibling(Constant_bit_select);
  if (Constant_part_select_range) {
    return true;
  }
  if (Constant_expression) return true;
  return false;
}

void CompileHelper::adjustUnsized(constant* c, int32_t size) {
  if (c == nullptr) return;
  int32_t csize = c->VpiSize();
  if (csize == -1) {
    UHDM::ExprEval eval;
    bool invalidValue = false;
    uint64_t lv = eval.get_uvalue(invalidValue, c);
    if (lv == 1) {
      if (size <= 64) {
        uint64_t mask = NumUtils::getMask(size);
        c->VpiValue("UINT:" + std::to_string(mask));
        c->VpiDecompile(std::to_string(mask));
        c->VpiConstType(vpiUIntConst);
      } else {
        std::string mask(size, '1');
        c->VpiValue("BIN:" + mask);
        c->VpiDecompile(mask);
        c->VpiConstType(vpiBinaryConst);
      }
    }
  }
}

int32_t CompileHelper::adjustOpSize(const typespec* tps, expr* cop,
                                    int32_t opIndex, UHDM::expr* rhs,
                                    DesignComponent* component,
                                    CompileDesign* compileDesign,
                                    ValuedComponentI* instance) {
  FileSystem* const fileSystem = FileSystem::getInstance();
  bool invalidValue = false;
  int32_t csize = cop->VpiSize();
  if (csize == 0) {
    expr* vexp = reduceExpr(
        cop, invalidValue, component, compileDesign, instance,
        fileSystem->toPathId(cop->VpiFile(),
                             compileDesign->getCompiler()->getSymbolTable()),
        cop->VpiLineNo(), nullptr);
    if (invalidValue == false && vexp) csize = vexp->VpiSize();
  }

  const typespec* rtps = nullptr;
  if (const UHDM::ref_typespec* rt = rhs->Typespec()) {
    rtps = rt->Actual_typespec();
  }
  if (rtps == nullptr) {
    rtps = tps;
  }
  if (rtps->UhdmType() == uhdmstruct_typespec) {
    struct_typespec* stps = (struct_typespec*)rtps;
    int32_t index = 0;
    for (typespec_member* member : *stps->Members()) {
      if (index == opIndex) {
        const UHDM::typespec* mtps = nullptr;
        if (const UHDM::ref_typespec* rt = member->Typespec()) {
          mtps = rt->Actual_typespec();
        }
        int32_t ncsize = Bits(
            mtps, invalidValue, component, compileDesign, Reduce::Yes, instance,
            fileSystem->toPathId(
                member->VpiFile(),
                compileDesign->getCompiler()->getSymbolTable()),
            member->VpiLineNo(), false);
        // Fix the size of the member:
        adjustUnsized(any_cast<constant*>(cop), ncsize);
        cop->VpiSize(ncsize);
        break;
      }
      index++;
    }
  } else if (rtps->UhdmType() == uhdmarray_typespec) {
    array_typespec* atps = (array_typespec*)rtps;
    if (const ref_typespec* ert = atps->Elem_typespec()) {
      int32_t ncsize = Bits(
          ert->Actual_typespec(), invalidValue, component, compileDesign,
          Reduce::Yes, instance,
          fileSystem->toPathId(rtps->VpiFile(),
                               compileDesign->getCompiler()->getSymbolTable()),
          rtps->VpiLineNo(), false);
      // Fix the size of the member:
      adjustUnsized(any_cast<constant*>(cop), ncsize);
      cop->VpiSize(ncsize);
    }
  } else if (rtps->UhdmType() == uhdmpacked_array_typespec) {
    // A positional pattern over a PACKED array (`unit_type_t [0:2] P =
    // '{PARALLEL, PARALLEL, PARALLEL}`): each operand is one element, so
    // size it to the element type.  This used to fall through to the
    // generic branch below, which sized every operand to the WHOLE array --
    // the first operand then filled all six bits and the other two were
    // dropped.
    packed_array_typespec* patps = (packed_array_typespec*)rtps;
    if (const ref_typespec* ert = patps->Elem_typespec()) {
      int32_t ncsize = Bits(
          ert->Actual_typespec(), invalidValue, component, compileDesign,
          Reduce::Yes, instance,
          fileSystem->toPathId(rtps->VpiFile(),
                               compileDesign->getCompiler()->getSymbolTable()),
          rtps->VpiLineNo(), false);
      if (ncsize > 0) {
        adjustUnsized(any_cast<constant*>(cop), ncsize);
        cop->VpiSize(ncsize);
      }
    }
  } else if (rtps->UhdmType() == uhdmlogic_typespec) {
    uint64_t fullSize = Bits(
        rtps, invalidValue, component, compileDesign, Reduce::Yes, instance,
        fileSystem->toPathId(rtps->VpiFile(),
                             compileDesign->getCompiler()->getSymbolTable()),
        rtps->VpiLineNo(), false);
    uint64_t innerSize = Bits(
        rtps, invalidValue, component, compileDesign, Reduce::Yes, instance,
        fileSystem->toPathId(rtps->VpiFile(),
                             compileDesign->getCompiler()->getSymbolTable()),
        rtps->VpiLineNo(), true);
    // Width of ONE pattern element.  `innerSize` is the INNERMOST dimension,
    // so `fullSize / innerSize` is the element COUNT, not the element width --
    // the two only coincide on a square array, which is why
    // `logic [7:0][7:0]` folded correctly while `logic [15:0][7:0]` gave every
    // element 16 bits instead of 8 (XiangShan's AES Rcon table `wire
    // [15:0][7:0] _GEN = '{...}`: patternSize came out 256 for a 128-bit
    // array, so only the first 8 elements fitted, each preceded by 8 zero
    // bits, and every AES/SM4 key-schedule result built from it was wrong).
    //
    // The element count is what the pattern itself says: one operand per
    // element.  Derive the width from that, and fall back to the old formula
    // when the operand count is not available or does not divide the width
    // (which keeps the 1-D `logic [N-1:0] x = '{bit, bit, ...}` case, where
    // the elements ARE bits and fullSize / innerSize == 1, working).
    uint64_t nelem = 0;
    if (const operation* rop = any_cast<const operation*>(rhs)) {
      if (rop->Operands()) nelem = rop->Operands()->size();
    }
    int32_t ncsize = 0;
    if (nelem != 0 && fullSize != 0 && (fullSize % nelem) == 0) {
      ncsize = (int32_t)(fullSize / nelem);
    } else if (innerSize != 0) {
      // innerSize is a Bits() result and can be 0 when the width is
      // unresolvable (e.g. a cyclic or too-deeply-nested type trips loop
      // detection); the guard avoids a divide-by-zero crash and leaves the
      // size unchanged.
      ncsize = (int32_t)(fullSize / innerSize);
    }
    if (ncsize != 0) {
      // Fix the size of the member:
      adjustUnsized(any_cast<constant*>(cop), ncsize);
      cop->VpiSize(ncsize);
    }
  } else {
    int32_t ncsize = Bits(
        rtps, invalidValue, component, compileDesign, Reduce::Yes, instance,
        fileSystem->toPathId(rtps->VpiFile(),
                             compileDesign->getCompiler()->getSymbolTable()),
        rtps->VpiLineNo(), false);
    // Fix the size of the member:
    adjustUnsized(any_cast<constant*>(cop), ncsize);
    cop->VpiSize(ncsize);
  }

  return cop->VpiSize();
}

UHDM::expr* CompileHelper::expandPatternAssignment(const typespec* tps,
                                                   UHDM::expr* rhs,
                                                   DesignComponent* component,
                                                   CompileDesign* compileDesign,
                                                   ValuedComponentI* instance) {
  FileSystem* const fileSystem = FileSystem::getInstance();
  Serializer& s = compileDesign->getSerializer();

  expr* result = rhs;
  if (tps == nullptr) return result;

  bool invalidValue = false;
  uint64_t size =
      Bits(tps, invalidValue, component, compileDesign, Reduce::Yes, instance,
           fileSystem->toPathId(rhs->VpiFile(),
                                compileDesign->getCompiler()->getSymbolTable()),
           rhs->VpiLineNo(), false);
  uint64_t patternSize = 0;

  // The declared type may be a TYPE PARAMETER still at its definition
  // default (`parameter type it_t = logic; parameter it_t INT = '0` in the
  // child, overridden by the parent's struct) while the pattern itself
  // carries the struct it was written for.  Folding CVA6 decoder's 9 x 64-bit
  // INTERRUPTS pattern into that 1-bit `logic` produced `1'd1` -- once every
  // member became foldable (Surelog #4195), where before the fold bailed on
  // the unreducible casts.  A struct / array pattern is never folded into a
  // bare `logic` declared type.
  if (tps->UhdmType() == uhdmlogic_typespec) {
    const logic_typespec* lts = (const logic_typespec*)tps;
    const bool bareLogic =
        (lts->Ranges() == nullptr || lts->Ranges()->empty()) &&
        lts->Elem_typespec() == nullptr;
    if (bareLogic) {
      if (const ref_typespec* prt = rhs->Typespec()) {
        if (const typespec* pts = prt->Actual_typespec()) {
          const UHDM_OBJECT_TYPE pt = pts->UhdmType();
          if (pt == uhdmstruct_typespec || pt == uhdmpacked_array_typespec ||
              pt == uhdmarray_typespec)
            return result;
        }
      }
    }
  }

  UHDM::ExprEval eval(true);
  rhs = eval.flattenPatternAssignments(s, tps, rhs);

  std::vector<int32_t> values(size, 0);
  if (rhs->UhdmType() == uhdmoperation) {
    operation* op = (operation*)rhs;
    int32_t opType = op->VpiOpType();
    if (opType == vpiConditionOp) {
      VectorOfany* ops = op->Operands();
      ops->at(1) = expandPatternAssignment(tps, (expr*)ops->at(1), component,
                                           compileDesign, instance);
      ops->at(2) = expandPatternAssignment(tps, (expr*)ops->at(2), component,
                                           compileDesign, instance);
      return result;
    } else if (opType == vpiAssignmentPatternOp) {
      VectorOfany* operands = op->Operands();
      if (operands) {
        // Get default
        int32_t defaultval = 0;
        bool taggedPattern = false;
        for (any* op : *operands) {
          if (op->UhdmType() == uhdmtagged_pattern) {
            taggedPattern = true;
            tagged_pattern* tp = (tagged_pattern*)op;
            if (const UHDM::ref_typespec* rt = tp->Typespec()) {
              if (const typespec* tpsi = rt->Actual_typespec()) {
                if (tpsi->VpiName() == "default") {
                  bool invalidValue = false;
                  UHDM::ExprEval eval;
                  defaultval = eval.get_value(
                      invalidValue,
                      reduceExpr(
                          tp->Pattern(), invalidValue, component, compileDesign,
                          instance,
                          fileSystem->toPathId(
                              tp->Pattern()->VpiFile(),
                              compileDesign->getCompiler()->getSymbolTable()),
                          tp->Pattern()->VpiLineNo(), nullptr));
                  // A default that is not constant leaves the pattern as is:
                  // `'{7: a[0], default: a[1]}` folded to all zeros.
                  if (invalidValue) return result;
                  break;
                }
              }
            }
          }
        }
        if (taggedPattern) {
          const typespec* rtps = nullptr;
          if (const ref_typespec* rt = rhs->Typespec()) {
            rtps = rt->Actual_typespec();
          }
          if (rtps == nullptr) {
            rtps = tps;
          }
          if (rtps->UhdmType() == uhdmstruct_typespec) {
            struct_typespec* stps = (struct_typespec*)rtps;
            int32_t valIndex = 0;
            // Apply default
            for (typespec_member* member : *stps->Members()) {
              uint64_t csize =
                  Bits(member, invalidValue, component, compileDesign,
                       Reduce::Yes, instance,
                       fileSystem->toPathId(
                           rhs->VpiFile(),
                           compileDesign->getCompiler()->getSymbolTable()),
                       rhs->VpiLineNo(), false);
              patternSize += csize;
              if (invalidValue) {
                return result;
              }
              for (uint64_t i = 0; i < csize; i++) {
                if (valIndex > (int32_t)(size - 1)) {
                  break;
                }
                {
                  int shift = (csize - 1 - i);
                  if (shift < 0 || shift >= 64) {
                    return result;
                  }
                }
                values[valIndex] =
                    (defaultval & ((uint64_t)1 << (csize - 1 - i))) ? 1 : 0;
                valIndex++;
              }
            }
            valIndex = 0;
            for (typespec_member* member : *stps->Members()) {
              uint64_t csize =
                  Bits(member, invalidValue, component, compileDesign,
                       Reduce::Yes, instance,
                       fileSystem->toPathId(
                           rhs->VpiFile(),
                           compileDesign->getCompiler()->getSymbolTable()),
                       rhs->VpiLineNo(), false);

              for (any* op : *operands) {
                bool found = false;
                int32_t val = 0;
                if (op->UhdmType() == uhdmtagged_pattern) {
                  taggedPattern = true;
                  tagged_pattern* tp = (tagged_pattern*)op;
                  if (const UHDM::ref_typespec* rt = tp->Typespec()) {
                    if (const typespec* tpsi = rt->Actual_typespec()) {
                      if (tpsi->VpiName() == member->VpiName()) {
                        bool invalidValue = false;
                        UHDM::ExprEval eval;
                        val = eval.get_value(
                            invalidValue,
                            reduceExpr(tp->Pattern(), invalidValue, component,
                                       compileDesign, instance,
                                       fileSystem->toPathId(
                                           tp->Pattern()->VpiFile(),
                                           compileDesign->getCompiler()
                                               ->getSymbolTable()),
                                       tp->Pattern()->VpiLineNo(), nullptr));
                        found = true;
                        if (invalidValue) {
                          return result;
                        }
                      }
                    }
                  }
                }

                for (uint64_t i = 0; i < csize; i++) {
                  if (valIndex > (int32_t)(size - 1)) {
                    break;
                  }
                  {
                    int shift = (csize - 1 - i);
                    if (shift < 0 || shift >= 64) {
                      return result;
                    }
                  }
                  if (found) {
                    values[valIndex] =
                        (val & ((uint64_t)1 << (csize - 1 - i))) ? 1 : 0;
                  }
                  valIndex++;
                }
              }
            }
          } else if (rtps->UhdmType() == uhdmpacked_array_typespec) {
            // parameter unit_type_t [0:N-1] P = '{default: PARALLEL, 2: X};
            // The default and every index-tagged entry are ELEMENT values:
            // lay each one down at the element width, in the position the
            // declared range gives that index (fpnew's FmtUnitTypes is
            // `[0:NUM_FMT-1]`, so index 0 is the MSB element).  Without this
            // branch the values stayed all-zero and every enum element read
            // as its first enumerator.
            const packed_array_typespec* patps =
                (const packed_array_typespec*)rtps;
            const typespec* petps = nullptr;
            if (const ref_typespec* rt = patps->Elem_typespec()) {
              petps = rt->Actual_typespec();
            }
            uint64_t ew = 0;
            if (petps != nullptr) {
              ew = Bits(petps, invalidValue, component, compileDesign,
                        Reduce::Yes, instance,
                        fileSystem->toPathId(
                            rhs->VpiFile(),
                            compileDesign->getCompiler()->getSymbolTable()),
                        rhs->VpiLineNo(), false);
            }
            if (invalidValue || ew == 0 || ew > 64 || (size % ew) != 0) {
              return result;
            }
            const uint64_t n = size / ew;
            int64_t rl = 0, rr = (int64_t)n - 1;
            if (patps->Ranges() && !patps->Ranges()->empty()) {
              const range* r0 = patps->Ranges()->at(0);
              bool rinv = false;
              UHDM::ExprEval reval;
              expr* le = reduceExpr(
                  (expr*)r0->Left_expr(), rinv, component, compileDesign,
                  instance,
                  fileSystem->toPathId(
                      rhs->VpiFile(),
                      compileDesign->getCompiler()->getSymbolTable()),
                  rhs->VpiLineNo(), nullptr);
              expr* re = reduceExpr(
                  (expr*)r0->Right_expr(), rinv, component, compileDesign,
                  instance,
                  fileSystem->toPathId(
                      rhs->VpiFile(),
                      compileDesign->getCompiler()->getSymbolTable()),
                  rhs->VpiLineNo(), nullptr);
              int64_t l = reval.get_value(rinv, le);
              int64_t r = reval.get_value(rinv, re);
              if (!rinv && (uint64_t)(std::abs(l - r) + 1) == n) {
                rl = l;
                rr = r;
              }
            }
            // MSB-first position of the element carrying index `idx`.
            auto elemPos = [&](int64_t idx, uint64_t& pos) -> bool {
              const int64_t lo = std::min(rl, rr);
              const int64_t hi = std::max(rl, rr);
              if (idx < lo || idx > hi) return false;
              pos = (rl <= rr) ? (uint64_t)(idx - rl) : (uint64_t)(rl - idx);
              return true;
            };
            auto putElem = [&](uint64_t pos, uint64_t val) {
              for (uint64_t i = 0; i < ew; i++) {
                const uint64_t vi = pos * ew + i;
                if (vi >= size) break;
                values[vi] = (val >> (ew - 1 - i)) & 1ULL;
              }
            };
            patternSize += size;
            for (uint64_t e = 0; e < n; e++) {
              putElem(e, (uint64_t)defaultval);
            }
            for (any* op : *operands) {
              if (op->UhdmType() != uhdmtagged_pattern) continue;
              tagged_pattern* tp = (tagged_pattern*)op;
              const ref_typespec* rt = tp->Typespec();
              const typespec* tpsi = rt ? rt->Actual_typespec() : nullptr;
              if (tpsi == nullptr || tpsi->UhdmType() != uhdminteger_typespec) {
                continue;
              }
              std::string_view v = ((integer_typespec*)tpsi)->VpiValue();
              v.remove_prefix(std::string_view("INT:").length());
              int64_t index = 0;
              if (!NumUtils::parseInt64(v, &index)) continue;
              bool einv = false;
              UHDM::ExprEval eeval;
              uint64_t val = eeval.get_uvalue(
                  einv,
                  reduceExpr(
                      tp->Pattern(), einv, component, compileDesign, instance,
                      fileSystem->toPathId(
                          tp->Pattern()->VpiFile(),
                          compileDesign->getCompiler()->getSymbolTable()),
                      tp->Pattern()->VpiLineNo(), nullptr));
              if (einv) {
                return result;
              }
              uint64_t pos = 0;
              if (elemPos(index, pos)) putElem(pos, val);
            }
          } else if (rtps->UhdmType() == uhdmlogic_typespec) {
            // Apply default
            // parameter logic[7:0] P = '{default: 1};
            //
            // The per-BIT fill below is only right for a SINGLE range, whose
            // elements are bits.  A multi-range packed logic has WORDS as its
            // elements -- `logic [NumDim-1:0][31:0] RepWidths = '{default:
            // RepWidth}` (iDMA's nd midend synth wrapper) -- and filling every
            // bit with the nonzero default turned `'{default: 32}` into ALL
            // ONES: each repetition width read 2^32-1 and every per-dimension
            // counter was mis-sized (cheshire's idma_nd_midend_synth row).
            // Lay the default down per element, at the element width that the
            // inner ranges (and an Elem_typespec) give.
            const logic_typespec* ltps = (const logic_typespec*)rtps;
            uint64_t lew = 1;
            bool lewInvalid = false;
            if (ltps->Ranges() && ltps->Ranges()->size() >= 2) {
              for (uint32_t ri = 1; ri < ltps->Ranges()->size(); ri++) {
                const range* rd = ltps->Ranges()->at(ri);
                bool dInvalid = false;
                UHDM::ExprEval reval;
                expr* dl = reduceExpr(
                    (expr*)rd->Left_expr(), dInvalid, component, compileDesign,
                    instance,
                    fileSystem->toPathId(
                        rhs->VpiFile(),
                        compileDesign->getCompiler()->getSymbolTable()),
                    rhs->VpiLineNo(), nullptr);
                expr* dr = reduceExpr(
                    (expr*)rd->Right_expr(), dInvalid, component, compileDesign,
                    instance,
                    fileSystem->toPathId(
                        rhs->VpiFile(),
                        compileDesign->getCompiler()->getSymbolTable()),
                    rhs->VpiLineNo(), nullptr);
                int64_t l = reval.get_value(dInvalid, dl);
                int64_t r = reval.get_value(dInvalid, dr);
                if (dInvalid) {
                  lewInvalid = true;
                  break;
                }
                lew *= (uint64_t)(std::abs(l - r) + 1);
              }
            }
            if (!lewInvalid && ltps->Elem_typespec() &&
                ltps->Elem_typespec()->Actual_typespec()) {
              bool eInvalid = false;
              uint64_t ebits =
                  Bits(ltps->Elem_typespec()->Actual_typespec(), eInvalid,
                       component, compileDesign, Reduce::Yes, instance,
                       fileSystem->toPathId(
                           rhs->VpiFile(),
                           compileDesign->getCompiler()->getSymbolTable()),
                       rhs->VpiLineNo(), false);
              if (eInvalid || ebits == 0)
                lewInvalid = true;
              else
                lew *= ebits;
            }
            patternSize += size;
            if (!lewInvalid && lew > 1 && lew <= 64 && (size % lew) == 0) {
              const uint64_t n = size / lew;
              for (uint64_t e = 0; e < n; e++)
                for (uint64_t i = 0; i < lew; i++)
                  values[e * lew + i] =
                      ((uint64_t)defaultval >> (lew - 1 - i)) & 1ULL;
            } else {
              for (uint64_t i = 0; i < size; i++) {
                values[i] = defaultval;
              }
            }
            // Apply any other indexed value
            for (any* op : *operands) {
              if (op->UhdmType() == uhdmtagged_pattern) {
                taggedPattern = true;
                tagged_pattern* tp = (tagged_pattern*)op;
                if (const UHDM::ref_typespec* rt = tp->Typespec()) {
                  if (const typespec* tpsi = rt->Actual_typespec()) {
                    if (tpsi->UhdmType() == uhdminteger_typespec) {
                      integer_typespec* itps = (integer_typespec*)tpsi;
                      std::string_view v = itps->VpiValue();
                      v.remove_prefix(std::string_view("INT:").length());
                      int64_t index;
                      if (NumUtils::parseInt64(v, &index)) {
                        // A value that does not reduce to a constant leaves
                        // the pattern as is (it was skipped, keeping the
                        // default bit).
                        bool vInvalid = false;
                        expr* pattern = reduceExpr(
                            tp->Pattern(), vInvalid, component, compileDesign,
                            instance,
                            fileSystem->toPathId(
                                tp->Pattern()->VpiFile(),
                                compileDesign->getCompiler()->getSymbolTable()),
                            tp->Pattern()->VpiLineNo(), nullptr);
                        if (vInvalid || pattern == nullptr ||
                            pattern->UhdmType() != uhdmconstant)
                          return result;
                        UHDM::ExprEval eval;
                        int32_t val =
                            eval.get_value(vInvalid, (constant*)pattern);
                        if (vInvalid) return result;
                        if (index >= 0 && index < ((int64_t)size))
                          values[size - index - 1] = val;
                      }
                    }
                  }
                }
              }
            }
          }
        } else {
          int32_t valIndex = 0;
          int32_t opIndex = 0;
          for (any* op : *operands) {
            expr* cop = (expr*)op;
            UHDM::ExprEval eval;
            expr* vexp = reduceExpr(
                cop, invalidValue, component, compileDesign, instance,
                fileSystem->toPathId(
                    cop->VpiFile(),
                    compileDesign->getCompiler()->getSymbolTable()),
                cop->VpiLineNo(), nullptr);
            uint64_t v = eval.get_uvalue(invalidValue, vexp);
            int32_t csize = adjustOpSize(tps, cop, opIndex, rhs, component,
                                         compileDesign, instance);
            if (invalidValue) {
              return result;
            }
            patternSize += csize;
            for (int32_t i = 0; i < csize; i++) {
              if (valIndex > (int32_t)(size - 1)) {
                break;
              }

              int shift = (csize - 1 - i);
              if (shift < 0 || shift >= 64) {
                return result;
              }

              values[valIndex] = (v & (1ULL << (shift))) ? 1 : 0;
              valIndex++;
            }
            opIndex++;
          }
        }
      }
    }
  }

  if (tps->UhdmType() == uhdmpacked_array_typespec) {
    const packed_array_typespec* atps = (const packed_array_typespec*)tps;
    const typespec* etps = nullptr;
    if (const ref_typespec* rt = atps->Elem_typespec()) {
      etps = rt->Actual_typespec();
    }
    if (etps != nullptr) {
      UHDM_OBJECT_TYPE etps_type = etps->UhdmType();
      if (size > 1) {
        if (etps_type == uhdmenum_typespec && patternSize) {
          // A packed array of ENUMS folds to one BIN constant typed with the
          // array typespec, exactly like a logic packed array does below:
          // ExprEval's element select (reducePackedElemSelect) slices it by
          // the declared ranges.  It used to be materialised as a
          // packed_array_var holding one enum_var PER BIT (six elements for
          // fpnew's three-format FmtUnitTypes), which no element select could
          // read -- every `FmtUnitTypes[fmt] == PARALLEL` generate condition
          // was unresolvable and fpnew_opgroup_block elaborated no arm.
          std::string bin;
          bin.reserve(size);
          for (uint64_t i = 0; i < size; i++)
            bin.push_back(values[i] ? '1' : '0');
          constant* c = s.MakeConstant();
          c->VpiFile(rhs->VpiFile());
          c->VpiLineNo(rhs->VpiLineNo());
          c->VpiColumnNo(rhs->VpiColumnNo());
          c->VpiEndLineNo(rhs->VpiEndLineNo());
          c->VpiEndColumnNo(rhs->VpiEndColumnNo());
          c->VpiSize(size);
          c->VpiValue("BIN:" + bin);
          c->VpiConstType(vpiBinaryConst);
          c->VpiDecompile(std::to_string(size) + "\'b" + bin);
          ref_typespec* crt = s.MakeRef_typespec();
          crt->VpiParent(c);
          crt->Actual_typespec(const_cast<typespec*>(tps));
          c->Typespec(crt);
          result = c;
        }
      }
    }
  } else if (tps->UhdmType() == uhdmlogic_typespec) {
    if (patternSize) {
      constant* c = s.MakeConstant();
      c->VpiFile(rhs->VpiFile());
      c->VpiLineNo(rhs->VpiLineNo());
      c->VpiColumnNo(rhs->VpiColumnNo());
      c->VpiEndLineNo(rhs->VpiEndLineNo());
      c->VpiEndColumnNo(rhs->VpiEndColumnNo());
      result = c;
      // `values` is a PER-BIT array (MSB first) sized to the typespec, and is
      // correct at any width.  Packing it into a uint64_t is not: above 63
      // bits `(uint64_t)1 << (patternSize - 1 - i)` is undefined behaviour,
      // and indexing past values.size() is too.  Emit BIN, which has no width
      // limit, whenever the value does not fit.
      const uint64_t nbits = std::min<uint64_t>(patternSize, values.size());
      if (nbits > 64) {
        std::string bin;
        bin.reserve(nbits);
        for (uint64_t i = 0; i < nbits; i++)
          bin.push_back(values[i] ? '1' : '0');
        result->VpiSize(size);
        result->VpiValue("BIN:" + bin);
        c->VpiConstType(vpiBinaryConst);
        result->VpiDecompile(std::to_string(size) + "\'b" + bin);
      } else {
        uint64_t value = 0;
        for (uint64_t i = 0; i < nbits; i++) {
          value |= (values[i]) ? ((uint64_t)1 << (nbits - 1 - i)) : 0;
        }
        result->VpiSize(size);
        result->VpiValue("UINT:" + std::to_string(value));
        // Deliberately NOT setting VpiConstType here: the pre-existing path
        // left it unset, and setting it makes adjustSize() take its UINT
        // branch and rewrite VpiDecompile, which changes 9 unrelated goldens
        // for no gain.  The >64-bit branch above does set it, because those
        // constants are new and BIN handling in adjustSize() is what they want.
        result->VpiDecompile(std::to_string(size) + "\'d" +
                             std::to_string(value));
      }
    }
  } else if (tps->UhdmType() == uhdmstruct_typespec) {
    if (!invalidValue) {
      result = rhs;
    }
  }
  return result;
}

bool CompileHelper::valueRange(Value* val, const UHDM::typespec* lhstps,
                               const UHDM::typespec* rhstps,
                               DesignComponent* component,
                               CompileDesign* compileDesign,
                               ValuedComponentI* instance) {
  if (!lhstps || !rhstps) return false;
  range* r = nullptr;
  UHDM_OBJECT_TYPE type = lhstps->UhdmType();
  switch (type) {
    case uhdmlogic_typespec: {
      logic_typespec* lts = (logic_typespec*)lhstps;
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
      break;
    }
    case uhdmarray_typespec: {
      array_typespec* lts = (array_typespec*)lhstps;
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
      break;
    }
    case uhdmpacked_array_typespec: {
      packed_array_typespec* lts = (packed_array_typespec*)lhstps;
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
      break;
    }
    case uhdmbit_typespec: {
      bit_typespec* lts = (bit_typespec*)lhstps;
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
      break;
    }
    case uhdmint_typespec: {
      int_typespec* lts = (int_typespec*)lhstps;
      if (lts->Ranges() && !lts->Ranges()->empty()) {
        r = (*lts->Ranges())[0];
      }
      break;
    }
    default:
      break;
  }
  bool isSigned = false;
  type = rhstps->UhdmType();
  switch (type) {
    case uhdmlogic_typespec: {
      logic_typespec* tps = (logic_typespec*)rhstps;
      isSigned = tps->VpiSigned();
      break;
    }
    case uhdmbit_typespec: {
      bit_typespec* tps = (bit_typespec*)rhstps;
      isSigned = tps->VpiSigned();
      break;
    }
    case uhdmint_typespec: {
      int_typespec* tps = (int_typespec*)rhstps;
      isSigned = tps->VpiSigned();
      break;
    }
    default:
      break;
  }
  if (r) {
    bool invalidValue = false;
    expr* lv = reduceExpr((any*)r->Left_expr(), invalidValue, component,
                          compileDesign, instance, BadPathId, 0, nullptr, true);
    expr* rv = reduceExpr((any*)r->Right_expr(), invalidValue, component,
                          compileDesign, instance, BadPathId, 0, nullptr, true);
    UHDM::ExprEval eval;
    int64_t lvv = eval.get_value(invalidValue, lv);
    int64_t rvv = eval.get_value(invalidValue, rv);
    if (invalidValue == false) {
      val->setRange(lvv, rvv);
    }
  }
  val->setSigned(isSigned);
  return false;
}

void CompileHelper::setRange(UHDM::constant* c, Value* val,
                             CompileDesign* compileDesign) {
  if (!val || !c) return;
  Serializer& s = compileDesign->getSerializer();
  uint16_t lr = val->getLRange();
  uint16_t rr = val->getRRange();
  if (lr || rr) {
    logic_typespec* tps = s.MakeLogic_typespec();
    ref_typespec* tpsRef = s.MakeRef_typespec();
    tpsRef->VpiParent(c);
    tpsRef->Actual_typespec(tps);
    c->Typespec(tpsRef);
    range* r = s.MakeRange();
    r->VpiParent(tps);
    VectorOfrange* ranges = s.MakeRangeVec();
    ranges->push_back(r);
    tps->Ranges(ranges);
    constant* lc = s.MakeConstant();
    lc->VpiValue("UINT:" + std::to_string(lr));
    r->Left_expr(lc);
    constant* rc = s.MakeConstant();
    rc->VpiValue("UINT:" + std::to_string(rr));
    r->Right_expr(rc);
  }
}

void CompileHelper::compileLetDeclaration(DesignComponent* component,
                                          const FileContent* fC,
                                          NodeId Let_declaration,
                                          CompileDesign* compileDesign) {
  Serializer& s = compileDesign->getSerializer();
  NodeId nameId = fC->Child(Let_declaration);
  const std::string_view name = fC->SymName(nameId);
  NodeId Let_port_list = fC->Sibling(nameId);
  NodeId Expression;
  if (fC->Type(Let_port_list) == VObjectType::paLet_port_list) {
    Expression = fC->Sibling(Let_port_list);
  } else {
    Expression = Let_port_list;
  }
  auto ios =
      compileTfPortList(component, nullptr, fC, Let_port_list, compileDesign);
  component->lateBinding(false);
  let_decl* decl = s.MakeLet_decl();
  decl->VpiName(name);
  fC->populateCoreMembers(Let_declaration, Let_declaration, decl);
  expr* exp = (expr*)compileExpression(component, fC, Expression, compileDesign,
                                       Reduce::No, decl, nullptr, false);
  component->lateBinding(true);
  VectorOfexpr* exprs = s.MakeExprVec();
  exprs->push_back(exp);
  decl->Expressions(exprs);
  VectorOfseq_formal_decl* args = s.MakeSeq_formal_declVec();
  // A `let` with no port list (`let LOCK = 1;`) has no formals:
  // compileTfPortList returns null for it, and the dereference segfaulted
  // (hdlconvertor std2017 p612).
  if (ios) {
    for (auto io : *ios) {
      seq_formal_decl* formal = s.MakeSeq_formal_decl();
      formal->VpiName(io->VpiName());
      formal->VpiParent(exp);
      args->push_back(formal);
    }
  }
  LetStmt* stmt = new LetStmt(decl, args, exp);
  component->insertLetStmt(name, stmt);
}

bool CompileHelper::elaborationSystemTask(DesignComponent* component,
                                          const FileContent* fC, NodeId id,
                                          CompileDesign* compileDesign) {
  NodeId taskNameId = fC->Child(id);
  NodeId NumberOrArgList = fC->Sibling(taskNameId);
  NodeId ArgList = NumberOrArgList;
  if (fC->Type(ArgList) != VObjectType::paList_of_arguments) {
    ArgList = fC->Sibling(ArgList);
  }
  NodeId Expression = fC->Child(ArgList);
  // The message (LRM 20.10): a string literal, or a concatenation of them
  // (`{"assert failed: ", "x"}`), joined into one literal.
  auto literalOf = [fC](NodeId expression) -> std::string_view {
    NodeId Primary = fC->Child(expression);
    if (fC->Type(Primary) != VObjectType::paPrimary) return {};
    NodeId Primary_literal = fC->Child(Primary);
    if (fC->Type(Primary_literal) != VObjectType::paPrimary_literal) return {};
    NodeId StringId = fC->Child(Primary_literal);
    if (fC->Type(StringId) != VObjectType::slStringLiteral) return {};
    return fC->SymName(StringId);
  };
  std::string text(literalOf(Expression));
  if (text.empty() && Expression) {
    NodeId Concatenation = fC->Child(fC->Child(Expression));
    if (fC->Type(Concatenation) == VObjectType::paConcatenation) {
      std::string joined;
      for (NodeId e = fC->Child(Concatenation); e; e = fC->Sibling(e)) {
        std::string_view lit = literalOf(e);
        if (lit.size() < 2) {
          joined.clear();
          break;
        }
        joined.append(lit.substr(1, lit.size() - 2));
      }
      if (!joined.empty()) text = StrCat("\"", joined, "\"");
    }
  }
  if (text.empty()) text = "\"\"";
  std::string_view name = fC->SymName(taskNameId);
  Serializer& s = compileDesign->getSerializer();
  UHDM::sys_task_call* scall = s.MakeSys_task_call();
  fC->populateCoreMembers(id, id, scall);
  scall->VpiName(name);
  VectorOfany* args = s.MakeAnyVec();
  scall->Tf_call_args(args);
  constant* c = s.MakeConstant();
  args->push_back(c);
  c->VpiValue(std::string("STRING:") + std::string(text));
  c->VpiDecompile(text);
  c->VpiConstType(vpiStringConst);
  component->addElabSysCall(scall);
  // Do NOT emit the diagnostic here: this runs while compiling the module
  // DEFINITION, before the instantiation hierarchy is known, so it would fire
  // even for a module that is only conditionally instantiated and excluded in
  // this configuration (e.g. CVA6 `cva6_accel_first_pass_decoder`, guarded by
  // `if (CVA6Cfg.EnableAccelerator)` = false).  The stored elab sys call is
  // instead fired by UhdmWriter when the ELABORATED (instantiated) module is
  // written, so it only reports for modules actually present in the design.
  return true;
}

}  // namespace SURELOG
