/*
 Copyright 2021 Alain Dargelas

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

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include <algorithm>
#include <chrono>
#include <climits>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <string>
#include <string_view>
#include <system_error>
#include <tuple>
#include <vector>

#include "Surelog/API/Surelog.h"
#include "Surelog/CommandLine/CommandLineParser.h"
#include "Surelog/Common/FileSystem.h"
#include "Surelog/Common/PlatformFileSystem.h"
#include "Surelog/Design/Design.h"
#include "Surelog/Design/FileContent.h"
#include "Surelog/Design/ModuleInstance.h"
#include "Surelog/DesignCompile/CompileDesign.h"
#include "Surelog/DesignCompile/CompileHelper.h"
#include "Surelog/DesignCompile/ElaboratorHarness.h"
#include "Surelog/ErrorReporting/Error.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/SourceCompile/Compiler.h"
#include "Surelog/SourceCompile/SymbolTable.h"
#include "Surelog/Utils/StringUtils.h"

// UHDM
#include <uhdm/ExprEval.h>
#include <uhdm/always.h>
#include <uhdm/assignment.h>
#include <uhdm/attribute.h>
#include <uhdm/begin.h>
#include <uhdm/constant.h>
#include <uhdm/cont_assign.h>
#include <uhdm/design.h>
#include <uhdm/enum_const.h>
#include <uhdm/enum_typespec.h>
#include <uhdm/event_control.h>
#include <uhdm/expr.h>
#include <uhdm/gen_scope.h>
#include <uhdm/gen_scope_array.h>
#include <uhdm/int_typespec.h>
#include <uhdm/module_inst.h>
#include <uhdm/net.h>
#include <uhdm/operation.h>
#include <uhdm/package.h>
#include <uhdm/param_assign.h>
#include <uhdm/ref_typespec.h>
#include <uhdm/return_stmt.h>
#include <uhdm/task_func.h>
#include <uhdm/variables.h>
#include <uhdm/vpi_uhdm.h>
#include <uhdm/vpi_user.h>
#include <uhdm/vpi_visitor.h>

using ::testing::ElementsAre;

namespace SURELOG {
namespace {

namespace fs = std::filesystem;

// Compiles one SystemVerilog file the way the surelog command does, with
// `args`, and keeps the compiler alive for the checks.
class SvDesign {
 public:
  explicit SvDesign(std::string_view text,
                    const std::vector<std::string>& args = {}) {
    m_dir =
        fs::path(testing::TempDir()) /
        StrCat("Elaboration-",
               testing::UnitTest::GetInstance()->current_test_info()->name(),
               "-",
               std::chrono::steady_clock::now().time_since_epoch().count());
    fs::create_directories(m_dir);
    m_fileSystem = std::make_unique<PlatformFileSystem>(m_dir);
    m_previousFileSystem = FileSystem::setInstance(m_fileSystem.get());
    std::ofstream(m_dir / "t.sv") << text;
    m_symbols = std::make_unique<SymbolTable>();
    m_errors = std::make_unique<ErrorContainer>(m_symbols.get());
    m_clp =
        std::make_unique<CommandLineParser>(m_errors.get(), m_symbols.get());
    std::vector<std::string> argv{"surelog",    "-parse",
                                  "-nobuiltin", "-nocache",
                                  "-nostdout",  "-noprecompiledcache",
                                  "-o",         (m_dir / "out").string()};
    argv.insert(argv.end(), args.begin(), args.end());
    argv.push_back((m_dir / "t.sv").string());
    std::vector<const char*> cargv;
    cargv.reserve(argv.size());
    for (const std::string& a : argv) cargv.push_back(a.c_str());
    EXPECT_TRUE(m_clp->parseCommandLine(cargv.size(), cargv.data()));
    m_compiler = start_compiler(m_clp.get());
    if (m_compiler)
      m_design = UhdmDesignFromVpiHandle(get_uhdm_design(m_compiler));
  }
  ~SvDesign() {
    shutdown_compiler(m_compiler);
    FileSystem::setInstance(m_previousFileSystem);
    std::error_code ec;
    fs::remove_all(m_dir, ec);
  }
  SvDesign(const SvDesign&) = delete;
  SvDesign& operator=(const SvDesign&) = delete;

  UHDM::design* get() const { return m_design; }
  // The reports of `type`, by the symbol each names.
  std::vector<std::string> reports(ErrorDefinition::ErrorType type) const {
    std::vector<std::string> out;
    for (const Error& e : m_errors->getErrors())
      if (e.getType() == type && !e.getLocations().empty())
        out.emplace_back(
            m_symbols->getSymbol(e.getLocations().front().m_object));
    return out;
  }

 private:
  fs::path m_dir;
  std::unique_ptr<PlatformFileSystem> m_fileSystem;
  FileSystem* m_previousFileSystem = nullptr;
  std::unique_ptr<SymbolTable> m_symbols;
  std::unique_ptr<ErrorContainer> m_errors;
  std::unique_ptr<CommandLineParser> m_clp;
  scompiler* m_compiler = nullptr;
  UHDM::design* m_design = nullptr;
};
#if 0
TEST(Elaboration, ExprFromPpTree) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(
      "`define A {1'b1, 2'b10}\n"
      "\n"
      "`define B '{1'b1, 2'b10}\n"
      "\n"
      "module top();\n"
      "parameter p1 = `A;\n"
      "parameter p2 = `B;\n"
      "endmodule\n");

  // Get handles
  auto insts = design->getTopLevelModuleInstances();
  ModuleInstance* top = nullptr;
  DesignComponent* component = nullptr;
  if (!insts.empty()) {
    top = insts.at(0);
    component = top->getDefinition();
  }
  NodeId root = fC->getRootNode();
  EXPECT_NE(top, nullptr);

  std::vector<NodeId> assigns =
      fC->sl_collect_all(root, VObjectType::paParam_assignment);
  EXPECT_EQ(assigns.size(), 2);
  for (NodeId param_assign : assigns) {
    NodeId param = fC->Child(param_assign);
    const std::string_view name = fC->SymName(param);
    NodeId rhs = fC->Sibling(param);
    // Not reduced
    UHDM::expr* exp1 = (UHDM::expr*)helper.compileExpression(
        component, fC, rhs, compileDesign, Reduce::No, nullptr, top, true);
    EXPECT_EQ(exp1->UhdmType(), UHDM::uhdmoperation);
    // Reduced
    UHDM::expr* exp2 = (UHDM::expr*)helper.compileExpression(
        component, fC, rhs, compileDesign, Reduce::Yes, nullptr, top, true);
    if (name == "p1") {
      EXPECT_EQ(exp2->UhdmType(), UHDM::uhdmconstant);
      bool invalidValue = false;
      UHDM::ExprEval eval;
      EXPECT_EQ(eval.get_value(invalidValue, exp2), 6);
    }
  }
}
TEST(Elaboration, ExprFromText) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(
      "module top();\n"
      "parameter p1 = 1 << 4;\n"
      "parameter p2 = (p1 >> 2) << 2;\n"
      "parameter p3 = (p2 * 2) / 2;\n"
      "endmodule\n");

  // Get handles
  auto insts = design->getTopLevelModuleInstances();
  ModuleInstance* top = nullptr;
  DesignComponent* component = nullptr;
  if (!insts.empty()) {
    top = insts.at(0);
    component = top->getDefinition();
  }
  NodeId root = fC->getRootNode();
  EXPECT_NE(top, nullptr);

  std::vector<NodeId> assigns =
      fC->sl_collect_all(root, VObjectType::paParam_assignment);
  EXPECT_EQ(assigns.size(), 3);
  for (NodeId param_assign : assigns) {
    NodeId param = fC->Child(param_assign);
    NodeId rhs = fC->Sibling(param);
    // Reduced
    UHDM::expr* exp = (UHDM::expr*)helper.compileExpression(
        component, fC, rhs, compileDesign, Reduce::Yes, nullptr, top, true);
    EXPECT_EQ(exp->UhdmType(), UHDM::uhdmconstant);
    bool invalidValue = false;
    UHDM::ExprEval eval;
    EXPECT_EQ(eval.get_value(invalidValue, exp), 16);
  }
}

TEST(Elaboration, ExprUsePackage) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  // Preprocess, Parse, Compile, Elaborate
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
  `define FOO 4
  package pkg;
    parameter p0 = `FOO;
  endpackage
  module top();
    parameter p1 = 1 << pkg::p0;
    parameter p2 = (p1 >> 2) << 2;
    parameter p3 = (p2 * 2) / 2;
  endmodule)");

  // Get handles
  auto insts = design->getTopLevelModuleInstances();
  ModuleInstance* top = nullptr;
  DesignComponent* component = nullptr;
  if (!insts.empty()) {
    top = insts.at(0);
    component = top->getDefinition();
  }
  EXPECT_NE(top, nullptr);
  NodeId root = fC->getRootNode();
  NodeId moduleRoot = fC->sl_collect(root, VObjectType::paModule_declaration);
  EXPECT_TRUE(moduleRoot);

  std::vector<NodeId> assigns =
      fC->sl_collect_all(moduleRoot, VObjectType::paParam_assignment);
  EXPECT_EQ(assigns.size(), 3);
  for (NodeId param_assign : assigns) {
    NodeId param = fC->Child(param_assign);
    NodeId rhs = fC->Sibling(param);
    // Reduced
    UHDM::expr* exp = (UHDM::expr*)helper.compileExpression(
        component, fC, rhs, compileDesign, Reduce::Yes, nullptr, top, true);
    EXPECT_EQ(exp->UhdmType(), UHDM::uhdmconstant);
    bool invalidValue = false;
    UHDM::ExprEval eval;
    EXPECT_EQ(eval.get_value(invalidValue, exp), 16);
  }
}

TEST(Elaboration, DollarBits) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  // Preprocess, Parse, Compile, Elaborate
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
  package pkg;
    typedef struct packed {
      logic[7:0] x;
      logic      z;
    } struct_t;
  endpackage : pkg
  module dut #(parameter int Width = 1) ();
  endmodule
  module top (input pkg::struct_t in);
    localparam int SyncWidth = $bits({in,in.x});
    dut #(.Width($bits({in.x}))) dut1();
    dut #(.Width($bits({in}))) dut2();
    dut #(.Width($bits(in))) dut3();
    dut #(.Width($bits({in,in.x}))) dut4();
  endmodule // top)");
  auto insts = design->getTopLevelModuleInstances();
  ModuleInstance* top = nullptr;
  if (!insts.empty()) {
    top = insts.at(0);
  }
  EXPECT_NE(top, nullptr);
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      UHDM::ExprEval eval;
      EXPECT_EQ(eval.get_value(invalidValue, rhs), 17);
    }
    for (auto sub : *topMod->Modules()) {
      const std::string_view instName = sub->VpiName();
      for (auto passign : *sub->Param_assigns()) {
        UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
        bool invalidValue = false;
        UHDM::ExprEval eval;
        uint64_t val = eval.get_value(invalidValue, rhs);
        if (instName == "dut1") {
          EXPECT_EQ(val, 8);
        } else if (instName == "dut2") {
          EXPECT_EQ(val, 9);
        } else if (instName == "dut3") {
          EXPECT_EQ(val, 9);
        } else if (instName == "dut4") {
          EXPECT_EQ(val, 17);
        }
      }
    }
  }
}

TEST(Elaboration, DollarBitsHier) {
  CompileHelper helper;
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  // Preprocess, Parse, Compile, Elaborate
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
  package my_pkg;
    typedef struct packed {
      logic [1:0] rxblvl;
      logic [15:0] nco;
    } uart_reg2hw_ctrl_reg_t;
    typedef struct  packed {
      uart_reg2hw_ctrl_reg_t ctrl;
    } uart_reg2hw_t;
  endpackage // my_pkg
  module top;
    my_pkg::uart_reg2hw_t reg2hw;
    parameter o = $bits(reg2hw.ctrl.nco);
  endmodule)");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      UHDM::ExprEval eval;
      EXPECT_EQ(eval.get_value(invalidValue, rhs), 16);
    }
  }
}

TEST(Elaboration, ConcatHexa) {
  CompileHelper helper;
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  // Preprocess, Parse, Compile, Elaborate
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
  module dut();
    localparam logic [31:0] JT = {
      4'h0,
      16'h4F54,
      11'h426,
      1'b1
    };
  endmodule)");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      UHDM::ExprEval eval;
      EXPECT_EQ(eval.get_value(invalidValue, rhs), 83183693);
    }
  }
}

TEST(Elaboration, ParamSubstituteWhenConstant) {
  CompileHelper helper;
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  // Preprocess, Parse, Compile, Elaborate
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
  package aes_pkg;
    parameter logic [7:0][3:0] X = 32'habcd;
  endpackage
  module aes_cipher_core;
    import aes_pkg::*;
    parameter logic [7:0][3:0] P = X;
  endmodule )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      EXPECT_EQ(rhs->UhdmType(), UHDM::uhdmconstant);
      UHDM::ExprEval eval;
      EXPECT_EQ(eval.get_value(invalidValue, rhs), 43981);
    }
  }
}

TEST(Elaboration, ParamSubstituteComplex) {
  CompileHelper helper;
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  // Preprocess, Parse, Compile, Elaborate
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top();

typedef logic [0:4]       fmt_logic_t;

typedef struct packed {
    int unsigned Width;
    logic        EnableVectors;
    logic        EnableNanBox;
    fmt_logic_t  FpFmtMask;
    fmt_logic_t IntFmtMask;
  } fpu_features_t;

localparam fpu_features_t RV64D_Xsflt = '{
    Width:         64,
    EnableVectors: 1'b1,
    EnableNanBox:  1'b1,
    FpFmtMask:     5'b11111,
    IntFmtMask:    4'b1111
  };
 localparam XLEN = 64;

localparam IS_XLEN64  = (XLEN == 32) ? 1'b0 : 1'b1;
localparam bit RVF = IS_XLEN64;
localparam bit RVD = IS_XLEN64;
localparam bit XF16    = 1'b0;
localparam bit XF16ALT = 1'b0;
localparam bit XF8     = 1'b0;
localparam bit XFVEC   = 1'b0;

localparam fpu_features_t FPU_FEATURES = '{
      Width:         64,
      EnableVectors: XFVEC,
      EnableNanBox:  1'b1,
      FpFmtMask:     {RVF, RVD, XF16, XF8, XF16ALT},
      IntFmtMask:    {XFVEC && XF8, XFVEC && (XF16 || XF16ALT), 1'b1, 1'b1}
    };
 parameter fpu_features_t   Features       = FPU_FEATURES;
 parameter fmt_logic_t      FpFmtMask     = Features.FpFmtMask;

localparam DEBUGME = FpFmtMask[0];

endmodule

)");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      if (passign->Lhs()->VpiName() == "DEBUGME") {
        UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
        bool invalidValue = false;
        EXPECT_EQ(rhs->UhdmType(), UHDM::uhdmconstant);
        UHDM::ExprEval eval;
        EXPECT_EQ(eval.get_value(invalidValue, rhs), 1);
      }
    }
  }
}

TEST(Elaboration, SignedBinConstParam) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top();
  parameter [1:0] p1 =  1'sb1;
  parameter [1:0] p2 =  2'sb10;
  parameter int p3 =  2'sb10;
  parameter int p4 =  3'sb101;
  parameter unsigned [3:0] p5 =  2'sb11; // 15
  parameter signed [3:0] p6 =  2'sb11; // -1
  parameter bit signed p7 = 1'sb1; // -1
  parameter logic signed [1:0] p8 = 2'sb11; // -1
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      EXPECT_EQ(rhs->UhdmType(), UHDM::uhdmconstant);
      UHDM::ExprEval eval;
      int64_t val = eval.get_value(invalidValue, rhs);
      const std::string_view name = passign->Lhs()->VpiName();
      if (name == "p1") {
        EXPECT_EQ(val, 3);
      } else if (name == "p2") {
        EXPECT_EQ(val, 2);
      } else if (name == "p3") {
        EXPECT_EQ(val, -2);
      } else if (name == "p4") {
        EXPECT_EQ(val, -3);
      } else if (name == "p5") {
        EXPECT_EQ(val, 15);
      } else if (name == "p6") {
        EXPECT_EQ(val, -1);
      } else if (name == "p7") {
        EXPECT_EQ(val, -1);
      } else if (name == "p8") {
        EXPECT_EQ(val, -1);
      }
    }
  }
}

TEST(Elaboration, SignedBinConstAssign) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top(output [3:0] x);
  reg [1:0] p1 =  1'sb1;
  reg [1:0] p2 =  2'sb10;
  int p3 =  2'sb10;
  assign x = '1;
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      EXPECT_EQ(rhs->UhdmType(), UHDM::uhdmconstant);
      UHDM::ExprEval eval;
      int64_t val = eval.get_value(invalidValue, rhs);
      const std::string_view name = cassign->Lhs()->VpiName();
      if (name == "p1") {
        // Val is 1, but it has a signed typespec (Meaning negative bin number)
        EXPECT_EQ(val, 3);
        const UHDM::int_typespec* itps = nullptr;
        if (const UHDM::ref_typespec* rt = rhs->Typespec()) {
          itps = rt->Actual_typespec<UHDM::int_typespec>();
        }
        EXPECT_EQ(itps->VpiSigned(), false);
      } else if (name == "p2") {
        EXPECT_EQ(val, 2);
      } else if (name == "x") {
        EXPECT_EQ(val, 15);
      }
    }
    for (auto var : *topMod->Variables()) {
      UHDM::expr* rhs = (UHDM::expr*)var->Expr();
      bool invalidValue = false;
      EXPECT_EQ(rhs->UhdmType(), UHDM::uhdmconstant);
      UHDM::ExprEval eval;
      int64_t val = eval.get_value(invalidValue, rhs);
      const std::string_view name = var->VpiName();
      if (name == "p3") {
        EXPECT_EQ(val, -2);
      }
    }
  }
}

TEST(Elaboration, WordSizeFuncArg) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top(output logic [31:0] o);
  typedef logic [31:0] word;   
   
  function automatic word element_sum(input word [1:0] w);
    return w[0] + w[1];
  endfunction
  parameter p = element_sum({32'h1234, 32'h5678}); 
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      EXPECT_EQ(rhs->UhdmType(), UHDM::uhdmconstant);
      UHDM::ExprEval eval;
      int64_t val = eval.get_value(invalidValue, rhs);
      EXPECT_EQ(val, 26796);
    }
  }
}

TEST(Elaboration, FuncNoArg) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top(output int o);
   parameter int X [1:0] = '{0, 1};

   function automatic int theta();
      return X[0];
   endfunction : theta

   parameter p = theta();
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      const std::string_view name = passign->Lhs()->VpiName();
      if (name == "p") {
        EXPECT_EQ(rhs->UhdmType(), UHDM::uhdmconstant);
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 1);
      }
    }
  }
}

TEST(Elaboration, FuncReturn) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top(output logic o);
   function automatic logic theta();
      for (int x = 0 ; x < 5 ; x++) begin
         logic a;
         a = 1'b1;
         return a;
      end
      return 1'b0;
   endfunction : theta

   parameter p = theta();
endmodule : top

  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      const std::string_view name = passign->Lhs()->VpiName();
      if (name == "p") {
        EXPECT_EQ(rhs->UhdmType(), UHDM::uhdmconstant);
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 1);
      }
    }
  }
}

TEST(Elaboration, StructValToLogic) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top();

   typedef struct packed {
      logic [1:0] a;
      logic [2:0] b;
      logic [1:0] c;
   } struct_t;

   typedef enum logic [1:0] {
      ENUM_ITEM = 2'b11
   } enum_t;

   parameter struct_t CTRL_RESET = '{
      a: ENUM_ITEM,
      b: '0,
      c: ENUM_ITEM
   };

   parameter  logic [6:0] RESVAL = CTRL_RESET;

endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      const std::string_view name = passign->Lhs()->VpiName();
      if (name == "RESVAL") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 99);
      }
    }
  }
}

TEST(Elaboration, DefaultValLogic) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top();
  parameter logic[7:0] P = '{default: 1};
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      const std::string_view name = passign->Lhs()->VpiName();
      if (name == "P") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 255);
      }
    }
  }
}

TEST(Elaboration, AssignmentBitOrder) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module dut();
   parameter logic [0:4] A = 0;
endmodule 

module top();
   typedef struct packed {
      logic [1:0] a;
      logic [2:0] b;
   } struct_1;
 
   parameter struct_1 X = '{a: 2'b10, b: 3'b110};

   dut #(.A(X)) u_dut();
endmodule

  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto inst : *topMod->Modules()) {
      for (auto passign : *inst->Param_assigns()) {
        UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
        bool invalidValue = false;
        const std::string_view name = passign->Lhs()->VpiName();
        if (name == "A") {
          UHDM::ExprEval eval;
          int64_t val = eval.get_value(invalidValue, rhs);
          EXPECT_EQ(val, 22);
        }
      }
    }
  }
}
#endif

// A module named by an escaped keyword, written with two blanks before its
// ports (as -vhd2sv writes an entity named `module`): the name is the
// keyword, and the module is a top.  The blanks were part of the name, and
// the module was not a top.
TEST(Elaboration, EscapedKeywordTop) {
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(
      "module \\module  (input a, output b);\n"
      "  assign b = a;\n"
      "endmodule\n");
  const auto& insts = design->getTopLevelModuleInstances();
  ASSERT_EQ(insts.size(), 1);
  EXPECT_EQ(std::string(insts.at(0)->getModuleName()), "UnitTest@module");
}

TEST(Elaboration, EnumConstElab) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module prim_subreg;
   parameter logic [4:0] RESVAL = '0;
endmodule // prim_subreg

module prim_subreg_shadow;
   typedef struct packed {
      logic [2:0] a;
      logic [1:0] b;
   } struct_t;

   typedef enum logic [2:0] {
      ENUM_ITEM = 3'b000
   } enum_t;

   parameter struct_t RESVAL = '{
      a: ENUM_ITEM,
      b: '1
   };

   prim_subreg #(
      .RESVAL(RESVAL)
   ) staged_reg ();
endmodule // prim_subreg_shadow

module top;
   typedef struct packed {
      logic [1:0] a;
      logic [2:0] b;
   } struct_t;

   typedef enum logic [1:0] {
      ENUM_ITEM = 2'b11
   } enum_t;

   parameter struct_t CTRL_RESET = '{
      a: ENUM_ITEM,
      b: '0
   };

   prim_subreg_shadow #(
      .RESVAL(CTRL_RESET)
   ) u_ctrl_reg_shadowed ();
endmodule // top
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);

  UHDM::visit_designs({hdesign}, std::cout);

  for (auto topMod : *udesign->TopModules()) {
    for (auto inst : *topMod->Modules()) {
      for (auto inst2 : *inst->Modules()) {
        for (auto passign : *inst2->Param_assigns()) {
          UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
          bool invalidValue = false;
          const std::string_view name = passign->Lhs()->VpiName();
          if (name == "RESVAL") {
            UHDM::ExprEval eval;
            int64_t val = eval.get_value(invalidValue, rhs);
            EXPECT_EQ(val, 24);
          }
        }
      }
    }
  }
}

TEST(Elaboration, ParamNoDefault) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module dut();
parameter logic [4:0] A = 0;
endmodule // dut

module top();
 typedef struct packed {
    logic [1:0] a;
 } struct_1;
    
 parameter struct_1 X = '{a: '1};
 
 dut #(.A(X)) u_dut();
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto inst : *topMod->Modules()) {
      for (auto passign : *inst->Param_assigns()) {
        UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
        bool invalidValue = false;
        const std::string_view name = passign->Lhs()->VpiName();
        if (name == "A") {
          UHDM::ExprEval eval;
          int64_t val = eval.get_value(invalidValue, rhs);
          EXPECT_EQ(val, 3);
        }
      }
    }
  }
}

TEST(Elaboration, ParamOverloading) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module prim_subreg;
   parameter logic [4:0] RESVAL = '0;
   int a = int'(RESVAL);
endmodule // prim_subreg

module prim_subreg_shadow;
   typedef struct packed {
      logic [2:0] a;
      logic [1:0] b;
   } struct_ab;

   parameter struct_ab RESVAL = '{
      a: '0,
      b: '1
   };

   prim_subreg #(
      .RESVAL(RESVAL)
   ) staged_reg();
   
endmodule // prim_subreg_shadow

module top;
   typedef struct packed {
      logic [1:0] a;
      logic [2:0] b;
   } struct_ab;
   parameter v1 = 1;
   parameter v2 = 0;
   
   parameter struct_ab CTRL_RESET = '{
    //  a: '1,
    //  b: '0
    v1, v2
   };

   prim_subreg_shadow #(
      .RESVAL(CTRL_RESET)
   ) u_ctrl_reg_shadowed();
endmodule // top
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto inst : *topMod->Modules()) {
      for (auto inst2 : *inst->Modules()) {
        for (auto passign : *inst2->Param_assigns()) {
          UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
          bool invalidValue = false;
          const std::string_view name = passign->Lhs()->VpiName();
          if (name == "RESVAL") {
            UHDM::ExprEval eval;
            int64_t val = eval.get_value(invalidValue, rhs);
            EXPECT_EQ(val, 8);
          }
        }
      }
    }
  }
}

TEST(Elaboration, BitSelect) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
package my_pkg;
   function automatic logic [7:0] sbox4_8bit(logic [7:0] state_in);
      return state_in;
   endfunction : sbox4_8bit

   function automatic logic [15:0] sbox4_16bit(logic [15:0] state_in);
      logic [15:0] state_out;
      state_out[0 : 7] = sbox4_8bit(state_in[0 +: 8]);
      state_out[8 : 15] = sbox4_8bit(state_in[0 +: 8]);
      state_out[2] = 1'b0;
      state_out[14] = 1'b1;
      return state_out;
   endfunction : sbox4_16bit
endpackage // my_pkg

module top(output logic [15:0] o);
   assign o = my_pkg::sbox4_16bit(16'hAB0F);
endmodule // top
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      const std::string_view name = cassign->Lhs()->VpiName();
      if (name == "o") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 0b0100111100001011);
      }
    }
  }
}

TEST(Elaboration, PartSelect) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
package my_pkg;
   function automatic logic [7:0] sbox4_8bit(logic [7:0] state_in);
      return state_in;
   endfunction : sbox4_8bit

   function automatic logic [15:0] sbox4_16bit(logic [15:0] state_in);
      logic [15:0] state_out;
      state_out[0 : 7] = sbox4_8bit(state_in[0 +: 8]);
      state_out[8 : 15] = 8'hAB;
      return state_out;
   endfunction : sbox4_16bit
endpackage // my_pkg

module top(output logic [15:0] o);
   assign o = my_pkg::sbox4_16bit(16'hAB0F);
endmodule // top
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      const std::string_view name = cassign->Lhs()->VpiName();
      if (name == "o") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 0b1010101100001111);
      }
    }
  }
}

TEST(Elaboration, IndexedPartSelect) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
package my_pkg;
   function automatic logic [7:0] sbox4_8bit(logic [7:0] state_in);
      return state_in;
   endfunction : sbox4_8bit

   function automatic logic [15:0] sbox4_16bit(logic [15:0] state_in);
      logic [15:0] state_out;
      state_out[0 +: 8] = sbox4_8bit(state_in[0 +: 8]);
      state_out[8 +: 8] = 8'hAB;
      return state_out;
   endfunction : sbox4_16bit
endpackage // my_pkg

module top(output logic [15:0] o);
   assign o = my_pkg::sbox4_16bit(16'hAB0F);
endmodule // top
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      const std::string_view name = cassign->Lhs()->VpiName();
      if (name == "o") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 0b1010101100001111);
      }
    }
  }
}

TEST(Elaboration, ConcatPartSelect) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
package my_pkg;
   function automatic logic [7:0] sbox4_8bit(logic [7:0] state_in);
      return state_in;
   endfunction : sbox4_8bit

   function automatic logic [15:0] sbox4_16bit(logic [15:0] state_in);
      logic [15:0] state_out;
      {state_out[15 : 8], state_out[7 : 0]} = {sbox4_8bit(state_in[0 +: 8]), sbox4_8bit(state_in[0 +: 8])};
      state_out[2] = 1'b0;
      state_out[14] = 1'b1;
      return state_out;
   endfunction : sbox4_16bit
endpackage // my_pkg

module top(output logic [15:0] o);
   assign o = my_pkg::sbox4_16bit(16'hAB0F);
  initial $display("o: %b", o);
endmodule // top
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      const std::string_view name = cassign->Lhs()->VpiName();
      if (name == "o") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 0b0100111100001011);
      }
    }
  }
}

TEST(Elaboration, StringMath1) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module Example();
  parameter OUTPUT = "FOO";
  function automatic [23:0] flip;
    input [23:0] inp;
    flip = ~inp;
  endfunction
  parameter DEBUG = flip(flip(OUTPUT[15:8]));
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      const std::string_view name = passign->Lhs()->VpiName();
      if (name == "DEBUG") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 79);
      }
    }
  }
}

TEST(Elaboration, StringMath2) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module dut2 #(parameter num_out_p="inv") ();
  parameter int P = num_out_p + 0;
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      const std::string_view name = passign->Lhs()->VpiName();
      if (name == "P") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 6909558);
      }
    }
  }
}

TEST(Elaboration, CaseStatement) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module GOOD();
endmodule

module top();
  parameter bit unsigned x_1b0 = 1'b0;
  parameter bit signed x_1sb0 = 1'sb0;
  parameter bit signed x_1sb1 = 1'sb1;
  parameter logic signed [1:0] x_2sb11 = 2'sb11;

  case (x_2sb11)
    x_1sb1: GOOD u2();
    default: BAD u3();
  endcase

  // Mix signed and unsigned
  case (x_2sb11)
    x_1b0:  BAD u1();
    x_1sb0: BAD u2();
    default: GOOD u3();
  endcase

  case (x_2sb11)
    x_1sb0:  BAD u1();
    x_1sb1: GOOD u2();
    default: BAD u3();
  endcase

endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto gen_array : *topMod->Gen_scope_arrays()) {
      for (auto gen_scope : *gen_array->Gen_scopes()) {
        for (auto mod : *gen_scope->Modules()) {
          EXPECT_EQ(mod->VpiDefName(), "UnitTest@GOOD");
        }
      }
    }
  }
}

TEST(Elaboration, DollarBitsArrayVar) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top(output int o);
   parameter P = 1;
   logic [7:P] key [2];
   assign o = $bits(key);
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      const std::string_view name = cassign->Lhs()->VpiName();
      if (name == "o") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 14);
      }
    }
  }
}

TEST(Elaboration, FuncImplicitSignedReturn) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top (o);
	output int o;
	function automatic signed get1;
            get1 = 1'b1;
	endfunction
	assign o = get1();
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      const std::string_view name = cassign->Lhs()->VpiName();
      if (name == "o") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, -1);
      }
    }
  }
}

TEST(Elaboration, SignedUnsigned) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top(out1, out2);
  output wire[10:0] out1;
  assign out1 = $signed((8'ha0));

  output logic signed [10:0] out2;
  assign out2 = $signed((8'h81));
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      const std::string_view name = cassign->Lhs()->VpiName();
      if (name == "out1") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 1952);
      } else if (name == "out2") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, -127);
      }
    }
  }
}

TEST(Elaboration, ContAssignConst) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module static_size_casting (
     output wire [ 7:0] out1,
     output wire [ 7:0] out2,
     output wire [15:0] out3,
     output wire [15:0] out4,
     output wire [15:0] out5,
     output wire [15:0] out6
);

  // 8-bit wide outputs.
  assign out1 = (1 << 15) + 1;  // Expected 8'b00000001; 
  assign out2 = 8'(1 << 15) + 1;  // Expected 8'b00000001; 

  // 16-bit wide outputs.
  assign out3 = 1 << 15;  // Expected 16'b1000000000000000; 
  assign out4 = 8'(1 << 15) + 1;  // Expected 16'b0000000000000001; 
  assign out5 = 16'(8'(1 << 15)) + 1;  // Expected 16'b0000000000000001; 
  assign out6 = {8{2'(1'b1)}};  // Expected 16'b0101010101010101; 

endmodule : static_size_casting
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      const std::string_view name = cassign->Lhs()->VpiName();
      UHDM::ExprEval eval;
      int64_t val = eval.get_value(invalidValue, rhs);
      if (name == "out1") {
        EXPECT_EQ(val, 1);
      } else if (name == "out2") {
        EXPECT_EQ(val, 1);
      } else if (name == "out3") {
        EXPECT_EQ(val, 0b1000000000000000);
      } else if (name == "out4") {
        EXPECT_EQ(val, 1);
      } else if (name == "out5") {
        EXPECT_EQ(val, 1);
      } else if (name == "out6") {
        EXPECT_EQ(val, 0b0101010101010101);
      }
    }
  }
}

TEST(Elaboration, ConstantPush) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top;
    logic [63:0] s1c;
    assign s1c = ('1 << 8) + 1;
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)cassign->Rhs();
      bool invalidValue = false;
      const std::string_view name = cassign->Lhs()->VpiName();
      UHDM::ExprEval eval;
      int64_t val = eval.get_value(invalidValue, rhs);
      if (name == "s1c") {
        EXPECT_EQ(val, ((ULLONG_MAX << 8) + 1));
      }
    }
  }
}

// A member of an enumeration, folded to its value in the elaborated
// package, keeps the type of its enumeration (#4856): the lint took
// `MuBi24True`, as long as its value `24'h969696`, for a literal.
TEST(Elaboration, FoldedEnumMemberKeepsEnumType) {
  CompileHelper helper;
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
package p;
  typedef enum logic [23:0] {
    MuBi24True = 24'h969696,
    MuBi24False = 24'h696969
  } mubi24_t;
  function automatic mubi24_t f(logic val);
    return (val ? MuBi24True : MuBi24False);
  endfunction
endpackage
module top;
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  int folded = 0;
  for (const UHDM::package* pack : *udesign->TopPackages()) {
    if (pack->Task_funcs() == nullptr) continue;
    for (const UHDM::task_func* tf : *pack->Task_funcs()) {
      const UHDM::return_stmt* ret =
          any_cast<const UHDM::return_stmt*>(tf->Stmt());
      if (ret == nullptr) continue;
      const UHDM::operation* op =
          any_cast<const UHDM::operation*>(ret->VpiCondition());
      ASSERT_NE(op, nullptr);
      for (size_t i = 1; i < op->Operands()->size(); ++i) {
        const UHDM::constant* c =
            any_cast<const UHDM::constant*>(op->Operands()->at(i));
        if (c == nullptr) continue;
        ++folded;
        ASSERT_NE(c->Typespec(), nullptr) << c->VpiDecompile();
        const UHDM::enum_typespec* et =
            c->Typespec()->Actual_typespec<UHDM::enum_typespec>();
        ASSERT_NE(et, nullptr) << c->VpiDecompile();
        EXPECT_EQ(et->VpiName(), "p::mubi24_t");
      }
    }
  }
  EXPECT_EQ(folded, 2);
}

// A ranged enumeration member `name[hi:lo] = base` (LRM 6.19.1) gives
// `base` to name<hi> and counts up to name<lo>, also when hi > lo: the
// descending range counted down (`reg_a[3:1] = 16` gave reg_a1 = 14).
// The three paths that expand it: a typedef in a package, a typedef in a
// module, an anonymous enumeration.
TEST(Elaboration, RangedEnumMembersCountUp) {
  CompileHelper helper;
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
package p;
  typedef enum logic [7:0] {A[3:1] = 8'd16, B, C[0:1] = 8'd30} p_t;
endpackage
module top;
  typedef enum logic [7:0] {D[5:3] = 8'd10, E} m_t;
  m_t m;
  enum logic [7:0] {F[2:1] = 8'd20, G} e;
endmodule
  )");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  std::map<std::string, int64_t> values;
  auto collect = [&](const UHDM::typespec* ts) {
    const UHDM::enum_typespec* et = any_cast<const UHDM::enum_typespec*>(ts);
    if (et == nullptr || et->Enum_consts() == nullptr) return;
    for (const UHDM::enum_const* c : *et->Enum_consts()) {
      std::string_view v = c->VpiValue();
      const size_t colon = v.find(':');
      ASSERT_NE(colon, std::string_view::npos) << c->VpiName();
      values[std::string(c->VpiName())] =
          std::stoll(std::string(v.substr(colon + 1)));
    }
  };
  for (const UHDM::package* pack : *udesign->AllPackages())
    if (pack->Typespecs())
      for (const UHDM::typespec* ts : *pack->Typespecs()) collect(ts);
  for (const UHDM::module_inst* m : *udesign->AllModules()) {
    if (m->Typespecs())
      for (const UHDM::typespec* ts : *m->Typespecs()) collect(ts);
    if (m->Nets())
      for (const auto* n : *m->Nets())
        if (n->Typespec()) collect(n->Typespec()->Actual_typespec());
    if (m->Variables())
      for (const UHDM::variables* v : *m->Variables())
        if (v->Typespec()) collect(v->Typespec()->Actual_typespec());
  }
  const std::map<std::string, int64_t> expected = {
      {"A3", 16}, {"A2", 17}, {"A1", 18}, {"B", 19},  {"C0", 30},
      {"C1", 31}, {"D5", 10}, {"D4", 11}, {"D3", 12}, {"E", 13},
      {"F2", 20}, {"F1", 21}, {"G", 22}};
  for (const auto& [name, value] : expected) {
    auto it = values.find(name);
    ASSERT_NE(it, values.end()) << name;
    EXPECT_EQ(it->second, value) << name;
  }
}

TEST(Elaboration, HierPathUnpacked) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  // Preprocess, Parse, Compile, Elaborate
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
package keymgr_pkg;
   parameter int Shares = 2;
   parameter int KeyWidth = 16;
   typedef struct packed {
      logic [Shares-1:0][KeyWidth-1:0] key;
   } hw_key_req_t;

   typedef struct  {
     logic [31:0] pair[2];
   } foo_t;
endpackage // keymgr_pkg

module top(output int o);
  keymgr_pkg::hw_key_req_t keymgr_key_i;
  keymgr_pkg::foo_t a;
  parameter p1 = $bits(keymgr_key_i.key[0]);
  parameter p2 = $bits(a.pair[0]);
endmodule // top
  )");
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::expr* rhs = (UHDM::expr*)passign->Rhs();
      bool invalidValue = false;
      const std::string_view name = passign->Lhs()->VpiName();
      if (name == "p1") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 16);
      } else if (name == "p2") {
        UHDM::ExprEval eval;
        int64_t val = eval.get_value(invalidValue, rhs);
        EXPECT_EQ(val, 32);
      }
    }
  }
}

// The message of an elaboration system task (LRM 20.10): a string literal,
// a concatenation of them, or none (#4860).
TEST(Elaboration, ElaborationTaskMessage) {
  SvDesign d(R"(
module top;
  if (1) $error({"assert failed: ", "x == 1"});
  if (1) $error("plain");
  if (1) $error;
endmodule
)",
             {"-elabuhdm"});
  ASSERT_NE(d.get(), nullptr);
  EXPECT_THAT(d.reports(ErrorDefinition::ELAB_SYSTEM_ERROR),
              ElementsAre("\"assert failed: x == 1\"", "\"plain\"", "\"\""));
}

// A generate-if comparing a negative signed parameter with an unsigned
// literal compares bit patterns (LRM 11.8.1, #4860): none of these fires.
TEST(Elaboration, GenerateIfUnsignedCompare) {
  SvDesign d(R"(
module top;
  typedef logic signed [3:0] int4_t;
  typedef logic signed [7:0] int8_t;
  localparam int4_t int4 = -1;
  localparam int8_t int8 = int4;
  localparam logic [3:0] u4 = int4;
  if (!(int4 == 4'b1111)) $error("A");
  if (!(int8 == 8'b11111111)) $error("B");
  if (u4 != 4'b1111) $error("C");
  if (-4'sd1 != 4'b1111) $error("D");
  if (int4 < 4'b0001) $error("E");
  if (!(int4 < 4'sb0001)) $error("F");
endmodule
)",
             {"-elabuhdm"});
  ASSERT_NE(d.get(), nullptr);
  EXPECT_TRUE(d.reports(ErrorDefinition::ELAB_SYSTEM_ERROR).empty());
}

// An attribute between `++`/`--` and its operand (LRM A.8.3) is an
// attribute of the operator, not an unsupported expression (#4859).
TEST(Elaboration, IncDecOperatorAttribute) {
  SvDesign d(R"(
module top(input clk);
  integer x, y, z;
  always @(posedge clk) begin
    (* bar *) y (* foo *) ++;
    (* bar *) ++ (* foo *) z;
    z = -- (* foo *) x;
  end
endmodule
)",
             {"-elabuhdm"});
  ASSERT_NE(d.get(), nullptr);
  EXPECT_TRUE(d.reports(ErrorDefinition::UHDM_UNSUPPORTED_EXPR).empty());
  std::vector<std::string> ops;
  for (auto topMod : *d.get()->TopModules()) {
    for (auto proc : *topMod->Process()) {
      const UHDM::event_control* ec = any_cast<const UHDM::event_control*>(
          any_cast<const UHDM::always*>(proc)->Stmt());
      ASSERT_NE(ec, nullptr);
      const UHDM::begin* body = any_cast<const UHDM::begin*>(ec->Stmt());
      ASSERT_NE(body, nullptr);
      for (const UHDM::any* st : *body->Stmts()) {
        const UHDM::any* e = st;
        if (const UHDM::assignment* a = any_cast<const UHDM::assignment*>(st))
          e = a->Rhs();
        const UHDM::operation* op = any_cast<const UHDM::operation*>(e);
        ASSERT_NE(op, nullptr);
        ASSERT_EQ(op->Operands()->size(), 1);
        std::string attrs;
        if (op->Attributes())
          for (const UHDM::attribute* at : *op->Attributes())
            attrs.append(" ").append(at->VpiName());
        ops.push_back(StrCat(op->VpiOpType(), " ",
                             op->Operands()->at(0)->VpiName(), attrs));
      }
    }
  }
  EXPECT_THAT(ops, ElementsAre(StrCat(vpiPostIncOp, " y foo"),
                               StrCat(vpiPreIncOp, " z foo"),
                               StrCat(vpiPreDecOp, " x foo")));
}

// A call of a function of a generate block that no instance takes is not an
// undefined function (#4857).
TEST(Elaboration, CallInUntakenGenerateBlock) {
  SvDesign d(R"(
module t #(parameter bit NL = 0) (input logic [3:0] a, output logic [3:0] y);
  if (NL) begin : g
    function automatic logic [3:0] rot(logic [3:0] c);
      return {c[2:0], c[3]};
    endfunction
    always_comb y = rot(a);
  end else begin : g2
    assign y = a;
  end
endmodule
module top(input logic [3:0] a, output logic [3:0] y);
  t u(.a(a), .y(y));
endmodule
)",
             {"-elabuhdm"});
  ASSERT_NE(d.get(), nullptr);
  EXPECT_TRUE(d.reports(ErrorDefinition::UHDM_UNDEFINED_TASK_FUNC).empty());
}

// A call nothing declares in a TAKEN generate branch is still reported,
// once, at its place in the elaborated copy; the untaken branch's is not.
TEST(Elaboration, UndefinedCallInTakenGenerateBlock) {
  SvDesign d(R"(
module t #(parameter bit S = 1) (input logic [3:0] a, output logic [3:0] y);
  if (S) begin : taken
    assign y = undef_taken(a);
  end else begin : untaken
    assign y = undef_untaken(a);
  end
endmodule
module top(input logic [3:0] a, output logic [3:0] y);
  t u(.a(a), .y(y));
endmodule
)",
             {"-elabuhdm"});
  ASSERT_NE(d.get(), nullptr);
  EXPECT_THAT(d.reports(ErrorDefinition::UHDM_UNDEFINED_TASK_FUNC),
              ElementsAre("undef_taken"));
}

// `const'(x)` (LRM 6.24.1) is a cast that keeps the type of its operand,
// not an unsupported data type (#4858).
TEST(Elaboration, ConstCast) {
  SvDesign d(R"(
module top(input logic [7:0] a, b, output logic [7:0] y);
  assign y = const'(a) ^ b;
endmodule
)",
             {"-elabuhdm"});
  ASSERT_NE(d.get(), nullptr);
  EXPECT_TRUE(d.reports(ErrorDefinition::UHDM_UNSUPPORTED_TYPE).empty());
  int casts = 0;
  for (auto topMod : *d.get()->TopModules()) {
    for (auto cassign : *topMod->Cont_assigns()) {
      const UHDM::operation* x =
          any_cast<const UHDM::operation*>(cassign->Rhs());
      ASSERT_NE(x, nullptr);
      const UHDM::operation* cast =
          any_cast<const UHDM::operation*>(x->Operands()->at(0));
      ASSERT_NE(cast, nullptr);
      EXPECT_EQ(cast->VpiOpType(), vpiCastOp);
      ASSERT_EQ(cast->Operands()->size(), 1);
      EXPECT_EQ(cast->Operands()->at(0)->VpiName(), "a");
      ++casts;
    }
  }
  EXPECT_EQ(casts, 1);
}

// A port with a direction and a named type cannot be an interface port
// (IEEE 1800-2017 23.2.2): an undefined name there is an undefined type,
// ANSI or not (#4862).  Type parameters, imported, $unit and class types
// still resolve.
TEST(Elaboration, UndefinedTypeOfDirectionPort) {
  SvDesign d(R"(
package p; typedef logic [3:0] w_t; endpackage
typedef logic [1:0] u_t;
class C; endclass
module a_m (input undef_a_t a, output undef_b_t b);
endmodule
module n_m (a, b);
  input undef_e_t a;
  output undef_f_t b;
endmodule
module ok_m import p::*; #(parameter type T = logic) (
  input T t, input w_t w, input p::w_t pw, input u_t u, input C c);
endmodule
module top;
  a_m am();
  n_m nm();
  ok_m om();
endmodule
)");
  ASSERT_NE(d.get(), nullptr);
  std::vector<std::string> undefined =
      d.reports(ErrorDefinition::COMP_UNDEFINED_TYPE);
  std::sort(undefined.begin(), undefined.end());
  undefined.erase(std::unique(undefined.begin(), undefined.end()),
                  undefined.end());
  EXPECT_THAT(undefined,
              ElementsAre("undef_a_t", "undef_b_t", "undef_e_t", "undef_f_t"));
}

}  // namespace
}  // namespace SURELOG
