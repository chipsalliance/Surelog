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

#include <functional>
#include <map>
#include <string>
#include <tuple>
#include <vector>

#include "Surelog/Design/Design.h"
#include "Surelog/DesignCompile/CompileDesign.h"
#include "Surelog/DesignCompile/CompileHelper.h"
#include "Surelog/DesignCompile/ElaboratorHarness.h"
#include "Surelog/DesignCompile/FoldedModelCheck.h"
#include "Surelog/SourceCompile/Compiler.h"
#include "Surelog/Utils/StringUtils.h"

// UHDM
#include <uhdm/ExprEval.h>
#include <uhdm/design.h>
#include <uhdm/uhdm.h>
#include <uhdm/vpi_user.h>

namespace SURELOG {

using ::testing::ElementsAre;

namespace {

TEST(Uhdm, PortType) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  // Preprocess, Parse, Compile, Elaborate, Create UHDM model
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
  module dut1(logic a, logic b);
  endmodule
  module dut2(input logic c, logic d);
  endmodule
  module dut3(output logic e, logic f);
  endmodule
  )");
  auto insts = design->getTopLevelModuleInstances();
  EXPECT_EQ(insts.size(), 3);
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    std::string_view instName = topMod->VpiName();
    EXPECT_EQ(topMod->Ports()->size(), 2);
    for (auto port : *topMod->Ports()) {
      if (instName == "UnitTest@dut1") {
        EXPECT_EQ(port->VpiDirection(), vpiInout);
      } else if (instName == "UnitTest@dut2") {
        EXPECT_EQ(port->VpiDirection(), vpiInput);
      } else if (instName == "UnitTest@dut3") {
        EXPECT_EQ(port->VpiDirection(), vpiOutput);
      } else {
        FAIL();
      }
    }
  }
}
TEST(Uhdm, Unsigned) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  // Preprocess, Parse, Compile, Elaborate, Create UHDM model
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
  module top();
    parameter logic [7:0] A = unsigned'(4); // A = 4
    parameter logic [7:0] B = $unsigned(-4); // B = 8'b11111100
    parameter logic [7:0] C = $unsigned(-4'sd4);// C = 8'b00001100
    parameter logic signed [7:0] D =  signed'(4'b1100); // D = -4
    parameter logic signed [7:0] E =  $signed(4'b1100); // E = -4
    parameter logic signed [7:0] F =  signed'(-4'sd4); // D = -4
  endmodule
  )");
  auto insts = design->getTopLevelModuleInstances();
  EXPECT_EQ(insts.size(), 1);
  Compiler* compiler = compileDesign->getCompiler();
  vpiHandle hdesign = compiler->getUhdmDesign();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(hdesign);
  for (auto topMod : *udesign->TopModules()) {
    EXPECT_EQ(topMod->Param_assigns()->size(), 6);
    for (auto passign : *topMod->Param_assigns()) {
      UHDM::parameter* p = (UHDM::parameter*)passign->Lhs();
      const std::string_view pname = p->VpiName();
      UHDM::constant* value = (UHDM::constant*)passign->Rhs();
      if (pname == "A") {
        EXPECT_EQ(value->VpiValue(), "UINT:4");
      } else if (pname == "B") {
        EXPECT_EQ(value->VpiValue(), "UINT:252");
      } else if (pname == "C") {
        EXPECT_EQ(value->VpiValue(), "UINT:12");
      } else if (pname == "D") {
        EXPECT_EQ(value->VpiValue(), "INT:-4");
      } else if (pname == "E") {
        EXPECT_EQ(value->VpiValue(), "INT:-4");
      } else if (pname == "F") {
        EXPECT_EQ(value->VpiValue(), "INT:-4");
      } else {
        FAIL();
      }
    }
  }
}

// One line per primitive of `m`, in order: "<vpiName>|<full name below the
// module>|<terminal index>:<actual>,..." (array elements behind "[]").
std::vector<std::string> primitiveSummary(const UHDM::module_inst* m) {
  std::vector<std::string> out;
  auto add = [&out, m](const UHDM::primitive* p, std::string_view tag) {
    std::string full(p->VpiFullName());
    if (full.compare(0, m->VpiFullName().size() + 1,
                     std::string(m->VpiFullName()) + ".") == 0)
      full.erase(0, m->VpiFullName().size() + 1);
    std::string line = StrCat(tag, p->VpiName(), "|", full, "|");
    if (p->Prim_terms() != nullptr) {
      for (const UHDM::prim_term* t : *p->Prim_terms()) {
        StrAppend(&line, t->VpiTermIndex(), ":",
                  t->Expr() != nullptr ? t->Expr()->VpiName() : "-", ",");
      }
    }
    out.push_back(line);
  };
  if (m->Primitives() != nullptr)
    for (const UHDM::primitive* p : *m->Primitives()) add(p, "");
  if (m->Primitive_arrays() != nullptr)
    for (const UHDM::primitive_array* a : *m->Primitive_arrays())
      if (a->Primitives() != nullptr)
        for (const UHDM::primitive* p : *a->Primitives()) add(p, "[]");
  return out;
}

// The instance name of a gate, switch or UDP is optional (IEEE 1800-2017
// 28.3, 29.8).  An unnamed instance took its first terminal for its name: it
// lost its output terminal in the folded model (a UDP lost all of them), and
// in both models was named after its definition or the instance before it.
// The second UDP of a list took the first one's terminals once elaborated.
TEST(Uhdm, UnnamedPrimitiveInstances) {
  CompileHelper helper;
  ElaboratorHarness eharness;

  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
primitive mux (o, a, b, s);
  output o; input a, b, s;
  table 0 ? 0 : 0; 1 ? 0 : 1; ? 0 1 : 0; ? 1 1 : 1; endtable
endprimitive
module top(input i1, i2, i3, i4, input [3:0] va, vb,
           output o1, o2, o3, o4, o5, o6, o7, o8, o9, output [3:0] vo,
           inout w);
and a1(o1, i1, i2), (o2, i3, i4);
or (o3, i1, i2);
and g[3:0] (vo, va, vb);
pullup (w);
bufif1 #2 (o4, i1, i2);
mux (o5, i1, i2, i3);
mux m1(o6, i1, i2, i3), m2(o7, i3, i2, i1);
mux (o8, i1, i2, i3), (o9, i3, i2, i1);
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  const std::vector<std::string> expected = {
      "a1|a1|0:o1,1:i1,2:i2,",           "|$and$9_21|0:o2,1:i3,2:i4,",
      "|$or$10_4|0:o3,1:i1,2:i2,",       "|$pullup$12_8|0:w,",
      "|$bufif1$13_11|0:o4,1:i1,2:i2,",  "|$mux$14_5|0:o5,1:i1,2:i2,3:i3,",
      "m1|m1|0:o6,1:i1,2:i2,3:i3,",      "m2|m2|0:o7,1:i3,2:i2,3:i1,",
      "|$mux$16_5|0:o8,1:i1,2:i2,3:i3,", "|$mux$16_23|0:o9,1:i3,2:i2,3:i1,",
  };
  ASSERT_NE(udesign->AllModules(), nullptr);
  ASSERT_NE(udesign->TopModules(), nullptr);
  int folded = 0;
  for (const UHDM::module_inst* m : *udesign->AllModules()) {
    if (m->VpiDefName() != "UnitTest@top") continue;
    ++folded;
    std::vector<std::string> got = primitiveSummary(m);
    // The folded model's array element: one gate standing for the array.
    ASSERT_FALSE(got.empty());
    EXPECT_EQ(got.back(), "[]g|g.g|0:vo,1:va,2:vb,");
    got.pop_back();
    EXPECT_THAT(got, ::testing::UnorderedElementsAreArray(expected));
  }
  EXPECT_EQ(folded, 1);
  EXPECT_EQ(udesign->TopModules()->size(), 1);
  for (const UHDM::module_inst* m : *udesign->TopModules()) {
    std::vector<std::string> got = primitiveSummary(m);
    ASSERT_FALSE(got.empty());
    got.pop_back();  // The array element, as above.
    EXPECT_THAT(got, ::testing::UnorderedElementsAreArray(expected));
  }
}
// The definition holds each instance's parameter overrides as written:
// named, positional (named by the definition's order), a type, `#4`, the
// values of a module the parser did not know yet, and an instance array's.
TEST(Uhdm, DefinitionParameterOverrides) {
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module m #(parameter int A = 1, parameter type T = logic,
           parameter int B = 2) (input a, output b);
  assign b = a;
endmodule
module top(input a, output b, c, d, e, output [1:0] f);
  m #(.A(3), .T(logic [1:0])) u1(.a(a), .b(b));
  m #(4, bit, 5) u2(.a(a), .b(c));
  m #6 u3(.a(a), .b(d));
  late #(7) u4(a, e);
  m #(.B(8)) u5[1:0] (.a(a), .b(f));
  m u6(.a(a), .b());
endmodule
module late #(parameter int L = 0) (input a, output b);
  assign b = a;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->AllModules(), nullptr);
  auto summary = [](std::string_view inst,
                    const UHDM::VectorOfparam_assign* pas) {
    std::string out(inst);
    out += ":";
    if (pas == nullptr) return out;
    for (const UHDM::param_assign* pa : *pas) {
      EXPECT_TRUE(pa->VpiOverriden());
      out += StrCat(" ", pa->Lhs() ? pa->Lhs()->VpiName() : "?", "=");
      if (const UHDM::constant* c = any_cast<const UHDM::constant*>(pa->Rhs()))
        out += c->VpiDecompile();
      else if (pa->Rhs() != nullptr &&
               any_cast<const UHDM::typespec*>(pa->Rhs()) != nullptr)
        out += "type";
    }
    return out;
  };
  std::vector<std::string> got;
  for (const UHDM::module_inst* m : *udesign->AllModules()) {
    if (m->VpiDefName() != "UnitTest@top") continue;
    if (m->Ref_modules())
      for (const UHDM::ref_module* r : *m->Ref_modules())
        got.push_back(summary(r->VpiName(), r->Param_assigns()));
    if (m->Module_arrays())
      for (const UHDM::module_array* r : *m->Module_arrays())
        got.push_back(summary(r->VpiName(), r->Param_assigns()));
  }
  EXPECT_THAT(got, ::testing::UnorderedElementsAre(
                       "u1: A=3 T=type", "u2: A=4 T=type B=5", "u3: A=6",
                       "u4: L=7", "u5: B=8", "u6:"));
}
// An instance in a generate block (if, else, for, case, a block of no
// condition) holds its positional overrides by name too.
TEST(Uhdm, DefinitionParameterOverridesInGenerate) {
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module m #(parameter int A = 1, parameter int B = 2) (input a, output b);
  assign b = a;
endmodule
module top #(parameter int S = 0) (input a, output [6:0] b);
  if (S == 0) begin : g1
    m #(3) u1(.a(a), .b(b[0]));
  end else begin : g2
    m #(4, 5) u2(.a(a), .b(b[0]));
  end
  for (genvar i = 0; i < 2; i++) begin : g3
    m #(6) u3(.a(a), .b(b[1 + i]));
  end
  case (S)
    0: begin : g4
      m #(7, 8) u4(.a(a), .b(b[3]));
    end
    default: begin : g5
      m #(.B(9)) u5(.a(a), .b(b[3]));
    end
  endcase
  generate
    begin : g6
      m #(10) u6(.a(a), .b(b[4]));
    end
  endgenerate
  if (1) begin : g7
    if (1) begin : g8
      m #(11) u7(.a(a), .b(b[5]));
    end
  end
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->AllModules(), nullptr);
  std::vector<std::string> got;
  std::function<void(const UHDM::any*)> walk = [&](const UHDM::any* x) {
    if (x == nullptr) return;
    if (const UHDM::ref_module* r = any_cast<const UHDM::ref_module*>(x)) {
      std::string out = StrCat(r->VpiName(), ":");
      if (r->Param_assigns())
        for (const UHDM::param_assign* pa : *r->Param_assigns()) {
          out += StrCat(" ", pa->Lhs() ? pa->Lhs()->VpiName() : "?", "=");
          if (const UHDM::constant* c =
                  any_cast<const UHDM::constant*>(pa->Rhs()))
            out += c->VpiDecompile();
        }
      got.push_back(out);
    } else if (const UHDM::gen_for* g = any_cast<const UHDM::gen_for*>(x)) {
      walk(g->VpiStmt());
    } else if (const UHDM::gen_if_else* ge =
                   any_cast<const UHDM::gen_if_else*>(x)) {
      walk(ge->VpiStmt());
      walk(ge->VpiElseStmt());
    } else if (const UHDM::gen_if* gi = any_cast<const UHDM::gen_if*>(x)) {
      walk(gi->VpiStmt());
    } else if (const UHDM::gen_case* gc = any_cast<const UHDM::gen_case*>(x)) {
      if (gc->Case_items())
        for (const UHDM::case_item* ci : *gc->Case_items()) walk(ci->Stmt());
    } else if (const UHDM::gen_region* gr =
                   any_cast<const UHDM::gen_region*>(x)) {
      walk(gr->VpiStmt());
    } else if (const UHDM::named_begin* nb =
                   any_cast<const UHDM::named_begin*>(x)) {
      if (nb->Stmts())
        for (const UHDM::any* y : *nb->Stmts()) walk(y);
    } else if (const UHDM::begin* b = any_cast<const UHDM::begin*>(x)) {
      if (b->Stmts())
        for (const UHDM::any* y : *b->Stmts()) walk(y);
    }
  };
  for (const UHDM::module_inst* m : *udesign->AllModules()) {
    if (m->VpiDefName() != "UnitTest@top" || m->Gen_stmts() == nullptr)
      continue;
    for (const UHDM::gen_stmt* g : *m->Gen_stmts()) walk(g);
  }
  EXPECT_THAT(got, ::testing::UnorderedElementsAre(
                       "u1: A=3", "u2: A=4 B=5", "u3: A=6", "u4: A=7 B=8",
                       "u5: B=9", "u6: A=10", "u7: A=11"));
}

// A definition's reference to its parameter is bound to it, unless an
// instance holds the same reference; an instance's copy is never bound to
// the definition's parameter.
// A net declaration assignment of a definition keeps its drive strength
// and its delay, as the elaborated instance does.
TEST(Uhdm, DefinitionNetDeclAssignStrengthDelay) {
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top(input wire y, output wire z);
  wire (strong0, weak1) #2 d = y;
  assign z = d;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  auto declAssign = [](const UHDM::module_inst* m) {
    const UHDM::cont_assign* r = nullptr;
    if (m->Cont_assigns())
      for (const UHDM::cont_assign* ca : *m->Cont_assigns())
        if (ca->VpiNetDeclAssign()) r = ca;
    return r;
  };
  ASSERT_NE(udesign->AllModules(), nullptr);
  ASSERT_NE(udesign->TopModules(), nullptr);
  for (const UHDM::module_inst* m :
       {udesign->AllModules()->front(), udesign->TopModules()->front()}) {
    const UHDM::cont_assign* ca = declAssign(m);
    ASSERT_NE(ca, nullptr);
    EXPECT_EQ(ca->VpiStrength0(), vpiStrongDrive);
    EXPECT_EQ(ca->VpiStrength1(), vpiWeakDrive);
    EXPECT_NE(ca->Delay(), nullptr);
  }
}

// An instance's connections in the definition: an empty positional one
// keeps its place, and `.a` is connected to `a`, as the elaborated model
// has them; `m u ();` has no connection.
TEST(Uhdm, DefinitionInstanceConnections) {
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top(input logic clk, input logic a, output logic q, output logic y);
  dff u0 (q, , clk);
  inv u1 (.a, .y(y));
  none u2 ();
endmodule
module dff(output logic q, output logic qb, input logic clk);
endmodule
module inv(input logic a, output logic y);
endmodule
module none;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->AllModules(), nullptr);
  const UHDM::module_inst* top = nullptr;
  for (const UHDM::module_inst* m : *udesign->AllModules())
    if (m->VpiDefName() == "UnitTest@top") top = m;
  ASSERT_NE(top, nullptr);
  ASSERT_NE(top->Ref_modules(), nullptr);
  // Each instance's connections: the name of a reference, "" for none.
  std::map<std::string, std::vector<std::string>> conns;
  for (const UHDM::ref_module* rm : *top->Ref_modules()) {
    std::vector<std::string>& v = conns[std::string(rm->VpiName())];
    if (rm->Ports())
      for (const UHDM::port* p : *rm->Ports())
        v.emplace_back(p->High_conn() ? p->High_conn()->VpiName() : "");
  }
  EXPECT_EQ(conns["u0"], (std::vector<std::string>{"q", "", "clk"}));
  EXPECT_EQ(conns["u1"], (std::vector<std::string>{"a", "y"}));
  EXPECT_TRUE(conns["u2"].empty());
}

// A generate loop inside a `generate ... endgenerate` region, and one
// inside another loop's block, is a gen_for of the definition (#4956): the
// definition dropped both, the elaborated model kept them.
TEST(Uhdm, DefinitionGenerateLoopInRegionAndBlock) {
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module top #(parameter W = 4) (input logic [W-1:0] a, output logic [W-1:0] y,
                               output logic [W-1:0] z);
  genvar i;
  generate
    for (i = 0; i < W; i = i + 1) begin : inv
      assign y[i] = ~a[i];
    end
  endgenerate
  for (genvar j = 0; j < 1; j++) begin : outer
    for (genvar k = 0; k < W; k++) begin : inner
      assign z[k] = a[k];
    end
  end
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->AllModules(), nullptr);
  const UHDM::module_inst* def = udesign->AllModules()->front();
  ASSERT_NE(def->Gen_stmts(), nullptr);
  // The gen_for statements of the definition, by the name of their block,
  // each with whether its block holds a continuous assignment.
  std::map<std::string, bool> loops;
  std::function<void(const UHDM::any*)> walk = [&](const UHDM::any* x) {
    if (x == nullptr) return;
    const UHDM::VectorOfany* st = nullptr;
    if (const auto* r = any_cast<const UHDM::gen_region*>(x)) {
      walk(r->VpiStmt());
    } else if (const auto* f = any_cast<const UHDM::gen_for*>(x)) {
      std::string name;
      bool assigns = false;
      if (const auto* nb = any_cast<const UHDM::named_begin*>(f->VpiStmt())) {
        name = std::string(nb->VpiName());
        if (nb->Stmts())
          for (const UHDM::any* y : *nb->Stmts())
            assigns = assigns || y->UhdmType() == UHDM::uhdmcont_assign;
      }
      loops[name] = assigns;
      walk(f->VpiStmt());
    } else if (const auto* nb = any_cast<const UHDM::named_begin*>(x)) {
      st = nb->Stmts();
    } else if (const auto* b = any_cast<const UHDM::begin*>(x)) {
      st = b->Stmts();
    }
    if (st)
      for (const UHDM::any* y : *st) walk(y);
  };
  for (const UHDM::gen_stmt* g : *def->Gen_stmts()) walk(g);
  EXPECT_EQ(loops, (std::map<std::string, bool>{
                       {"inv", true}, {"outer", false}, {"inner", true}}));
}

TEST(Uhdm, DefinitionParameterReferences) {
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module c #(parameter int P = 2) (output int a, output logic [P-1:0] v);
  assign a = P;
  assign v = '0;
endmodule
module top(output int a1, a2, output logic [1:0] v1, output logic [4:0] v2);
  c u1(.a(a1), .v(v1));
  c #(.P(5)) u2(.a(a2), .v(v2));
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->AllModules(), nullptr);
  // The parameter `a`'s continuous assignment reads, in a module.
  auto rhsActual = [](const UHDM::module_inst* m) -> const UHDM::any* {
    if (m->Cont_assigns() == nullptr) return nullptr;
    for (const UHDM::cont_assign* ca : *m->Cont_assigns())
      if (const UHDM::ref_obj* r = any_cast<const UHDM::ref_obj*>(ca->Rhs()))
        if (r->VpiName() == "P") return r->Actual_group();
    return nullptr;
  };
  auto param = [](const UHDM::module_inst* m) -> const UHDM::any* {
    if (m->Parameters() != nullptr)
      for (const UHDM::any* p : *m->Parameters())
        if (p->VpiName() == "P") return p;
    return nullptr;
  };
  const UHDM::module_inst* def = nullptr;
  for (const UHDM::module_inst* m : *udesign->AllModules())
    if (m->VpiDefName() == "UnitTest@c") def = m;
  ASSERT_NE(def, nullptr);
  ASSERT_NE(param(def), nullptr);
  EXPECT_EQ(rhsActual(def), param(def));
  // The reference of the port's range, `P` in `[P-1:0]`, if there is one.
  auto rangeActual = [](const UHDM::module_inst* m) -> const UHDM::any* {
    if (m->Ports() == nullptr) return nullptr;
    for (const UHDM::port* p : *m->Ports()) {
      if (p->VpiName() != "v" || p->Typespec() == nullptr) continue;
      const UHDM::logic_typespec* lt = any_cast<const UHDM::logic_typespec*>(
          p->Typespec()->Actual_typespec());
      if (lt == nullptr || lt->Ranges() == nullptr) continue;
      if (const UHDM::operation* op = any_cast<const UHDM::operation*>(
              lt->Ranges()->at(0)->Left_expr()))
        if (const UHDM::ref_obj* r =
                any_cast<const UHDM::ref_obj*>(op->Operands()->at(0)))
          return r->Actual_group();
    }
    return nullptr;
  };
  ASSERT_NE(udesign->TopModules(), nullptr);
  int instances = 0;
  for (const UHDM::module_inst* top : *udesign->TopModules()) {
    ASSERT_NE(top->Modules(), nullptr);
    for (const UHDM::module_inst* u : *top->Modules()) {
      ++instances;
      ASSERT_NE(param(u), nullptr);
      EXPECT_NE(param(u), param(def));
      // Its `a = P` (a reference, or the value the elaboration put in its
      // place) never names the definition's parameter.
      EXPECT_NE(rhsActual(u), param(def)) << u->VpiName();
      EXPECT_NE(rangeActual(u), param(def)) << u->VpiName();
    }
  }
  EXPECT_EQ(instances, 2);
}
TEST(Uhdm, OverriddenParameterValueIsNotSharedWithItsUse) {
  // An overridden parameter's value is the param_assign's own constant, of
  // the value's width (8 bits here: an untyped parameter takes the type of
  // its final value).  It was the very object `assign y = P;` used and
  // sized to y's 4 bits, so `{P, 4'h0}` folded to 8'h20, not 12'h120
  // (#4967).
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module ul #(parameter P = 4'h3) (output logic [3:0] y, output logic [11:0] z);
  assign y = P;
  assign z = {P, 4'h0};
endmodule
module up(output logic [3:0] y, output logic [11:0] z);
  ul #(.P(8'h12)) u(.y(y), .z(z));
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->TopModules(), nullptr);
  const UHDM::module_inst* u = nullptr;
  for (const UHDM::module_inst* top : *udesign->TopModules())
    if (top->Modules() != nullptr)
      for (const UHDM::module_inst* m : *top->Modules()) u = m;
  ASSERT_NE(u, nullptr);
  ASSERT_NE(u->Param_assigns(), nullptr);
  ASSERT_EQ(u->Param_assigns()->size(), 1u);
  const UHDM::param_assign* pa = u->Param_assigns()->at(0);
  const UHDM::constant* value = any_cast<const UHDM::constant*>(pa->Rhs());
  ASSERT_NE(value, nullptr);
  EXPECT_EQ(value->VpiDecompile(), "8'h12");
  EXPECT_EQ(value->VpiSize(), 8);
  EXPECT_EQ(value->VpiParent(), pa);
  ASSERT_NE(u->Cont_assigns(), nullptr);
  ASSERT_EQ(u->Cont_assigns()->size(), 2u);
  for (const UHDM::cont_assign* ca : *u->Cont_assigns()) {
    EXPECT_NE(ca->Rhs(), value);
    if (ca->Lhs()->VpiName() != "z") continue;
    // The concatenation, folded or not, is 12'h120.
    if (const UHDM::constant* c = any_cast<const UHDM::constant*>(ca->Rhs())) {
      UHDM::ExprEval eval;
      bool invalid = false;
      EXPECT_EQ(eval.get_value(invalid, c), 0x120);
      EXPECT_FALSE(invalid);
    }
  }
}

// A positional connection of a module the file defines later, and a
// terminal of a primitive or a gate, is an Expression node after the
// first: the definition compiles it whole, not its first operand (#4972).
TEST(Uhdm, DefinitionPositionalExpressionConnections) {
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
primitive myand(o, a, b);
  output o; input a, b;
  table
    1 1 : 1;
    0 ? : 0;
    ? 0 : 0;
  endtable
endprimitive
module top(c, a, b, y, y2, z);
input c, a, b;
output y, y2, z;
sub u (c, a & b, !a && b, y);
myand u1 (y2, a & b, c);
and g0 (z, a | b, c);
endmodule
module sub(c, x, w, y);
input c, x, w; output y;
assign y = x ^ c ^ w;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->AllModules(), nullptr);
  const UHDM::module_inst* top = nullptr;
  for (const UHDM::module_inst* m : *udesign->AllModules())
    if (m->VpiDefName() == "UnitTest@top") top = m;
  ASSERT_NE(top, nullptr);
  // An actual: the name of a reference, the operator of an operation.
  auto kind = [](const UHDM::any* x) -> std::string {
    if (x == nullptr) return "";
    if (const auto* o = any_cast<const UHDM::operation*>(x))
      return "op" + std::to_string(o->VpiOpType());
    return std::string(x->VpiName());
  };
  ASSERT_NE(top->Ref_modules(), nullptr);
  std::vector<std::string> u;
  for (const UHDM::ref_module* rm : *top->Ref_modules())
    if (rm->VpiName() == "u" && rm->Ports())
      for (const UHDM::port* p : *rm->Ports())
        u.push_back(kind(p->High_conn()));
  EXPECT_EQ(
      u, (std::vector<std::string>{"c", "op" + std::to_string(vpiBitAndOp),
                                   "op" + std::to_string(vpiLogAndOp), "y"}));
  ASSERT_NE(top->Primitives(), nullptr);
  std::map<std::string, std::vector<std::string>> terms;
  for (const UHDM::primitive* g : *top->Primitives())
    if (g->Prim_terms())
      for (const UHDM::prim_term* t : *g->Prim_terms())
        terms[std::string(g->VpiName())].push_back(kind(t->Expr()));
  EXPECT_EQ(terms["u1"], (std::vector<std::string>{
                             "y2", "op" + std::to_string(vpiBitAndOp), "c"}));
  EXPECT_EQ(terms["g0"], (std::vector<std::string>{
                             "z", "op" + std::to_string(vpiBitOrOp), "c"}));
}

TEST(Uhdm, BitsOfOverriddenUntypedParameter) {
  // An untyped parameter takes the type of its final value (IEEE 1800-2017
  // 6.20.2): `$bits(P)` is the width of the value the instance gives it,
  // not of the default (#4970).
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module ul #(parameter P = 4'h3) (output logic [15:0] z);
  assign z = $bits(P);
endmodule
module up(output logic [15:0] z0, z1, z2, z3, z4);
  ul u0(.z(z0));
  ul #(.P(8'h12)) u1(.z(z1));
  ul #(.P(5)) u2(.z(z2));
  ul #(.P(12'sd7)) u3(.z(z3));
  ul #(.P("abc")) u4(.z(z4));
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->TopModules(), nullptr);
  std::map<std::string, int64_t> bits;
  for (const UHDM::module_inst* top : *udesign->TopModules()) {
    if (top->Modules() == nullptr) continue;
    for (const UHDM::module_inst* m : *top->Modules()) {
      if (m->Cont_assigns() == nullptr) continue;
      for (const UHDM::cont_assign* ca : *m->Cont_assigns()) {
        const UHDM::constant* c = any_cast<const UHDM::constant*>(ca->Rhs());
        if (c == nullptr) continue;
        UHDM::ExprEval eval;
        bool invalid = false;
        int64_t v = eval.get_value(invalid, c);
        if (!invalid) bits[std::string(m->VpiName())] = v;
      }
    }
  }
  EXPECT_EQ(bits["u0"], 4);
  EXPECT_EQ(bits["u1"], 8);
  EXPECT_EQ(bits["u2"], 32);
  EXPECT_EQ(bits["u3"], 12);
  EXPECT_EQ(bits["u4"], 24);
}

TEST(Uhdm, SignedLiteralsFoldAsTwosComplement) {
  // A sized literal with the `s` marker is the two's complement of its
  // bits (IEEE 1800-2017 5.7.1), sign-extended in a signed context
  // (11.8.1-11.8.2).  These folded to 16'h0FFE, 0, 8 and -2 (#4977).
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module up(output logic [15:0] e, output logic n, output logic [31:0] s, t,
          output logic [15:0] f, output logic m);
  localparam P = 12'shFFE;
  assign e = 12'shFFE;
  assign n = 12'shFFE < 0;
  assign s = 12'sd7 + 1'sb1;
  assign t = -3 + 1'sb1;
  assign f = P;
  assign m = P < 0;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->TopModules(), nullptr);
  std::map<std::string, uint64_t> bits;
  for (const UHDM::module_inst* top : *udesign->TopModules()) {
    if (top->Cont_assigns() == nullptr) continue;
    for (const UHDM::cont_assign* ca : *top->Cont_assigns()) {
      const UHDM::constant* c = any_cast<const UHDM::constant*>(ca->Rhs());
      if (c == nullptr) continue;
      UHDM::ExprEval eval;
      bool invalid = false;
      const int64_t v = eval.get_value(invalid, c);
      if (!invalid) bits[std::string(ca->Lhs()->VpiName())] = (uint64_t)v;
    }
  }
  auto low = [&](const char* name, int width) {
    return bits[name] & ((width == 64) ? ~0ULL : ((1ULL << width) - 1));
  };
  EXPECT_EQ(low("e", 16), 0xFFFEu);
  EXPECT_EQ(low("n", 1), 1u);
  EXPECT_EQ(low("s", 32), 6u);
  EXPECT_EQ(low("t", 32), 0xFFFFFFFCu);
  EXPECT_EQ(low("f", 16), 0xFFFEu);
  EXPECT_EQ(low("m", 1), 1u);
}

TEST(Uhdm, UnsizedSignedLiteralsAre32BitSigned) {
  // An unsized literal with the `s` marker is of 32 bits and signed (IEEE
  // 1800-2017 5.7.1), sign-extended into a wider context (11.6, 11.8).
  // These folded to 0, 0, 40'h0080000000, 0 and 0 (#5008).  An unsigned
  // `'h` literal and a signed one with bit 31 clear are zero-extended.
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module us(output logic a, b, g, h, output logic signed [39:0] w, x, p, q,
          output logic [39:0] u);
  localparam PA = ('shFFFFFFFF == -1);
  localparam signed [39:0] PE = 'sh80000000;
  assign a = PA;
  assign b = ('shFFFFFFFF < 0);
  assign g = ('sd4294967295 == -1);
  assign h = ('sh80000000 + 1 < 0);
  assign w = 'sh80000000;
  assign x = PE;
  assign p = 'sh8;
  assign q = 32'sh80000000;
  assign u = 'h80000000;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->TopModules(), nullptr);
  std::map<std::string, uint64_t> bits;
  for (const UHDM::module_inst* top : *udesign->TopModules()) {
    if (top->Cont_assigns() == nullptr) continue;
    for (const UHDM::cont_assign* ca : *top->Cont_assigns()) {
      const UHDM::constant* c = any_cast<const UHDM::constant*>(ca->Rhs());
      if (c == nullptr) continue;
      UHDM::ExprEval eval;
      bool invalid = false;
      const int64_t v = eval.get_value(invalid, c);
      if (!invalid) bits[std::string(ca->Lhs()->VpiName())] = (uint64_t)v;
    }
  }
  auto low = [&](const char* name, int width) {
    EXPECT_EQ(bits.count(name), 1u) << name;
    return bits[name] & ((1ULL << width) - 1);
  };
  EXPECT_EQ(low("a", 1), 1u);
  EXPECT_EQ(low("b", 1), 1u);
  EXPECT_EQ(low("g", 1), 1u);
  EXPECT_EQ(low("h", 1), 1u);
  EXPECT_EQ(low("w", 40), 0xFF80000000u);
  EXPECT_EQ(low("x", 40), 0xFF80000000u);
  EXPECT_EQ(low("p", 40), 0x8u);
  EXPECT_EQ(low("q", 40), 0xFF80000000u);
  EXPECT_EQ(low("u", 40), 0x80000000u);
}

TEST(Uhdm, UnsignedComparisonIsOfTheWiderOperand) {
  // An unsigned operand makes a comparison unsigned, at the width of the
  // wider operand (IEEE 1800-2017 11.8.1).  An unsized literal and a
  // number are of 32 bits (5.7.1); a `longint` parameter is of 64 and a
  // `shortint` one of 16, zero-extended (11.8.2).  These folded to 0, 0,
  // 1, 1 and 1 (#5009).
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module uc(output logic a, b, c, d, e, f);
  localparam longint L = -1;
  localparam shortint S = -1;
  localparam PA = ('hFFFFFFFF == -1);
  assign a = PA;
  assign b = (32'hFFFFFFFF == -1);
  assign c = (32'hFFFFFFFF == L);
  assign d = (-1 < 'h0);
  assign e = (32'hFFFFFFFF == S);
  assign f = ('hFFFF == S);
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->TopModules(), nullptr);
  std::map<std::string, uint64_t> bits;
  for (const UHDM::module_inst* top : *udesign->TopModules()) {
    if (top->Cont_assigns() == nullptr) continue;
    for (const UHDM::cont_assign* ca : *top->Cont_assigns()) {
      const UHDM::constant* c = any_cast<const UHDM::constant*>(ca->Rhs());
      if (c == nullptr) continue;
      UHDM::ExprEval eval;
      bool invalid = false;
      const int64_t v = eval.get_value(invalid, c);
      if (!invalid) bits[std::string(ca->Lhs()->VpiName())] = (uint64_t)v & 1;
    }
  }
  for (const char* n : {"a", "b", "c", "d", "e", "f"})
    EXPECT_EQ(bits.count(n), 1u) << n;
  EXPECT_EQ(bits["a"], 1u);
  EXPECT_EQ(bits["b"], 1u);
  EXPECT_EQ(bits["c"], 0u);
  EXPECT_EQ(bits["d"], 0u);
  EXPECT_EQ(bits["e"], 0u);
  EXPECT_EQ(bits["f"], 1u);
}

TEST(Uhdm, SignedOverrideKeepsItsSign) {
  // An override by a signed literal is signed: `ext = P` sign-extends,
  // `P < 0` holds and `P + 1'sb1` is signed for `.P(12'shFFE)`, not for
  // `.P(12'hFFE)`.  The Value
  // store dropped the `s` marker, and both read as 12'hFFE (#4977).
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
module ul #(parameter P = 4'h3) (output logic [15:0] ext, output logic neg,
                                 output logic [31:0] sum);
  assign ext = P;
  assign neg = P < 0;
  assign sum = P + 1'sb1;
endmodule
module up(output logic [15:0] e1, e4, e7, output logic n1, n4, n7,
          output logic [31:0] s1, s4, s7);
  ul #(.P(12'shFFE)) u1(.ext(e1), .neg(n1), .sum(s1));
  ul #(.P(12'hFFE)) u4(.ext(e4), .neg(n4), .sum(s4));
  ul #(.P(12'sd7)) u7(.ext(e7), .neg(n7), .sum(s7));
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->TopModules(), nullptr);
  std::map<std::string, uint64_t> bits;
  for (const UHDM::module_inst* top : *udesign->TopModules()) {
    if (top->Modules() == nullptr) continue;
    for (const UHDM::module_inst* m : *top->Modules()) {
      if (m->Cont_assigns() == nullptr) continue;
      for (const UHDM::cont_assign* ca : *m->Cont_assigns()) {
        const UHDM::constant* c = any_cast<const UHDM::constant*>(ca->Rhs());
        if (c == nullptr) continue;
        UHDM::ExprEval eval;
        bool invalid = false;
        const int64_t v = eval.get_value(invalid, c);
        if (!invalid)
          bits[std::string(m->VpiName()) + "." +
               std::string(ca->Lhs()->VpiName())] = (uint64_t)v;
      }
    }
  }
  EXPECT_EQ(bits["u1.ext"] & 0xFFFF, 0xFFFEu);
  EXPECT_EQ(bits["u1.neg"] & 1, 1u);
  EXPECT_EQ(bits["u4.ext"] & 0xFFFF, 0x0FFEu);
  EXPECT_EQ(bits["u4.neg"] & 1, 0u);
  // 12'shFFE + 1'sb1 is -3; 12'hFFE + 1'sb1 is unsigned, 4095; 12'sd7 +
  // 1'sb1 is 6.
  EXPECT_EQ(bits["u1.sum"] & 0xFFFFFFFF, 0xFFFFFFFDu);
  EXPECT_EQ(bits["u4.sum"] & 0xFFFFFFFF, 0xFFFu);
  EXPECT_EQ(bits["u7.sum"] & 0xFFFFFFFF, 6u);
}

TEST(Uhdm, InterfacePortViewTakesTheConnectedParameters) {
  // An interface port is the interface instance connected to it (LRM 25.3):
  // the view under the child instance has that instance's parameter values,
  // not the interface's defaults (#4988), also through a module that only
  // passes the port on (`mid`).
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
interface my_iface #(parameter W = 3);
  logic [W-1:0] data;
endinterface
module sub (my_iface bus);
  always_comb bus.data = '0;
endmodule
module mid (my_iface bus);
  sub s(.bus(bus));
endmodule
module top (output logic [21:0] o22, output logic [2:0] o3);
  my_iface #(.W(22)) b22();
  my_iface b3();
  sub u22(.bus(b22));
  sub u3(.bus(b3));
  mid m22(.bus(b22));
  assign o22 = b22.data;
  assign o3 = b3.data;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->TopModules(), nullptr);
  std::map<std::string, int64_t> w, left;
  std::function<void(const UHDM::module_inst*, const std::string&)> walk =
      [&](const UHDM::module_inst* m, const std::string& name) {
        if (m->Modules()) {
          for (const UHDM::module_inst* c : *m->Modules()) {
            walk(c, name.empty() ? std::string(c->VpiName())
                                 : name + "." + std::string(c->VpiName()));
          }
        }
        if (m->Interfaces() == nullptr || name.empty()) return;
        {
          for (const UHDM::interface_inst* i : *m->Interfaces()) {
            if (i->Param_assigns()) {
              for (const UHDM::param_assign* pa : *i->Param_assigns()) {
                const UHDM::constant* c =
                    any_cast<const UHDM::constant*>(pa->Rhs());
                if (c == nullptr) continue;
                UHDM::ExprEval eval;
                bool invalid = false;
                int64_t v = eval.get_value(invalid, c);
                if (!invalid) w[name] = v;
              }
            }
            if (i->Variables()) {
              for (const UHDM::variables* v : *i->Variables()) {
                const UHDM::ref_typespec* rt = v->Typespec();
                const UHDM::logic_typespec* lt =
                    rt ? any_cast<const UHDM::logic_typespec*>(
                             rt->Actual_typespec())
                       : nullptr;
                if (lt == nullptr || lt->Ranges() == nullptr) continue;
                const UHDM::constant* c = any_cast<const UHDM::constant*>(
                    lt->Ranges()->at(0)->Left_expr());
                if (c == nullptr) continue;
                UHDM::ExprEval eval;
                bool invalid = false;
                int64_t l = eval.get_value(invalid, c);
                if (!invalid) left[name] = l;
              }
            }
          }
        }
      };
  for (const UHDM::module_inst* top : *udesign->TopModules()) walk(top, "");
  EXPECT_EQ(w["u22"], 22);
  EXPECT_EQ(left["u22"], 21);
  EXPECT_EQ(w["u3"], 3);
  EXPECT_EQ(left["u3"], 2);
  EXPECT_EQ(w["m22"], 22);
  EXPECT_EQ(left["m22"], 21);
  EXPECT_EQ(w["m22.s"], 22);
  EXPECT_EQ(left["m22.s"], 21);
}

TEST(Uhdm, InterfaceDefinitionKeepsMemberInitializers) {
  // An interface definition (uhdmallInterfaces) holds a variable's
  // initializer as the Expr of its net, and a net declaration assignment as
  // a continuous assignment, as a module definition does; -checkfolded
  // compares it with its instances (#4990).
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
interface ii_if;
  logic [9:0] start_addr = '1;
  wire [3:0] w = 4'h5;
endinterface
interface port_if (input int x);
  int start_addr = x;
endinterface
module ii (output logic [9:0] o, output logic [3:0] o3, output int o4);
  ii_if u ();
  port_if p (10);
  assign o = u.start_addr;
  assign o3 = u.w;
  assign o4 = p.start_addr;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  ASSERT_NE(udesign->AllInterfaces(), nullptr);
  bool init = false;
  bool netDeclAssign = false;
  bool portBound = false;
  for (const UHDM::interface_inst* i : *udesign->AllInterfaces()) {
    if (i->Nets())
      for (const UHDM::nets* n : *i->Nets()) {
        if (n->VpiName() != "start_addr") continue;
        // `logic [9:0] start_addr = '1;`
        if (any_cast<const UHDM::constant*>(n->Expr())) init = true;
        // `int start_addr = x;` reads the port's net.
        if (const UHDM::ref_obj* r = any_cast<const UHDM::ref_obj*>(n->Expr()))
          if (const UHDM::any* a = r->Actual_group())
            portBound = a->VpiName() == "x";
      }
    if (i->Cont_assigns())
      for (const UHDM::cont_assign* ca : *i->Cont_assigns())
        if (ca->VpiNetDeclAssign() && ca->Lhs() && ca->Lhs()->VpiName() == "w")
          netDeclAssign = true;
  }
  EXPECT_TRUE(init);
  EXPECT_TRUE(netDeclAssign);
  EXPECT_TRUE(portBound);
  int interfaceMismatches = 0;
  for (const FoldedMismatch& fm : checkFoldedModel(udesign))
    if (fm.kind.rfind("interface ", 0) == 0) interfaceMismatches++;
  EXPECT_EQ(interfaceMismatches, 0);
}
TEST(Uhdm, ImportedPackageVariableIsThePackages) {
  // `import pkg::*;` makes the package's variable visible in a module and an
  // interface (LRM 26.3); it does not give them a copy of it, and a
  // reference binds to the package's variable (#4996).
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
package pkg;
  int unsigned seed = 5;
endpackage
import pkg::*;
interface ifc;
  logic a;
endinterface
module m (output int unsigned o);
  ifc u ();
  assign o = seed;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  auto noSeed = [](const UHDM::instance* inst) {
    if (inst->Nets())
      for (const UHDM::nets* n : *inst->Nets())
        EXPECT_NE(n->VpiName(), "seed") << inst->VpiFullName();
    if (inst->Variables())
      for (const UHDM::variables* v : *inst->Variables())
        EXPECT_NE(v->VpiName(), "seed") << inst->VpiFullName();
  };
  ASSERT_NE(udesign->AllModules(), nullptr);
  ASSERT_NE(udesign->AllInterfaces(), nullptr);
  ASSERT_NE(udesign->TopModules(), nullptr);
  for (const UHDM::module_inst* d : *udesign->AllModules()) noSeed(d);
  for (const UHDM::interface_inst* d : *udesign->AllInterfaces()) noSeed(d);
  bool bound = false;
  for (const UHDM::module_inst* top : *udesign->TopModules()) {
    noSeed(top);
    if (top->Interfaces())
      for (const UHDM::interface_inst* i : *top->Interfaces()) noSeed(i);
  }
  for (const UHDM::module_inst* d : *udesign->AllModules()) {
    if (d->Cont_assigns() == nullptr) continue;
    for (const UHDM::cont_assign* ca : *d->Cont_assigns())
      if (const UHDM::ref_obj* r = any_cast<const UHDM::ref_obj*>(ca->Rhs()))
        if (const UHDM::any* a = r->Actual_group())
          bound = a->VpiName() == "seed" &&
                  any_cast<const UHDM::package*>(a->VpiParent()) != nullptr;
  }
  EXPECT_TRUE(bound);
}
TEST(Uhdm, PackageStructVariableKeepsItsInitializer) {
  // A package variable of a packed struct typedef, `const` or not, is held
  // as a net; its initializer is the net's Expr, in the package and in its
  // elaborated view alike (#5001).
  ElaboratorHarness eharness;
  Design* design;
  FileContent* fC;
  CompileDesign* compileDesign;
  std::tie(design, fC, compileDesign) = eharness.elaborate(R"(
package p;
  typedef struct packed {
    logic [3:0] op;
    logic       en;
  } ctl_t;
  const ctl_t CTL_NOP = '{op: 4'h9, en: 1'b1};
  ctl_t ctl_var = '{op: 4'h3, en: 1'b0};
endpackage
module m (output logic [3:0] o);
  assign o = p::CTL_NOP.op;
endmodule
)");
  Compiler* compiler = compileDesign->getCompiler();
  UHDM::design* udesign = UhdmDesignFromVpiHandle(compiler->getUhdmDesign());
  int withInit = 0;
  for (const UHDM::VectorOfpackage* pkgs :
       {udesign->AllPackages(), udesign->TopPackages()}) {
    ASSERT_NE(pkgs, nullptr);
    for (const UHDM::package* pk : *pkgs) {
      ASSERT_NE(pk->Nets(), nullptr);
      for (const UHDM::net* n : *pk->Nets()) {
        if (n->VpiName() != "CTL_NOP" && n->VpiName() != "ctl_var") continue;
        EXPECT_NE(n->Expr(), nullptr) << n->VpiFullName();
        if (n->Expr()) ++withInit;
      }
    }
  }
  EXPECT_EQ(withInit, 4);
}
}  // namespace
}  // namespace SURELOG
