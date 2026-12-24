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

// Source view, links: each design object kind links to the text that names
// it; one definition with several instances is shared, with each link
// naming its instance; containing, macro and synthetic links appear where
// the text is not exactly the object's.

#include <gtest/gtest.h>

#include <algorithm>
#include <cctype>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "SourceViewTestUtil.h"

namespace SURELOG::srcview {
namespace {

using UHDM::source_file;
using UHDM::source_link;
using UHDM::source_node;
using T = UHDM::UHDM_OBJECT_TYPE;

std::string lower(std::string_view s) {
  std::string out(s);
  std::transform(out.begin(), out.end(), out.begin(),
                 [](unsigned char ch) { return std::tolower(ch); });
  return out;
}

// The node a link points at names `name`: it is a name node spelling it, or
// a node of that name with a name node spelling it (VHDL: in any case).
bool namesIt(const source_link* l, std::string_view name, bool vhdl = false) {
  const source_node* n = l->Source_node();
  auto same = [&](std::string_view a) {
    return vhdl ? lower(a) == lower(name) : a == name;
  };
  if (n->VpiSourceKind() == vpiSrcName) return same(textOf(n));
  if (!same(n->VpiName())) return false;
  const auto names = nameNodes(n);
  return std::any_of(names.begin(), names.end(),
                     [&](const source_node* k) { return same(textOf(k)); });
}

// The one link to an object of `type` named `name` from the definition
// (exact) and the one from instance `instance` (shared): both on the same
// node, which names the object, with `role`.
void expectDefAndInstance(const Compiled& c, T type, std::string_view name,
                          std::string_view instance, int32_t role,
                          std::string_view spelled, bool vhdl = false,
                          std::optional<T> elaboratedType = std::nullopt) {
  const T elaborated = elaboratedType.value_or(type);
  SCOPED_TRACE(std::string(name));
  const source_link* def = linkTo(c, type, name, vpiOriginExact);
  ASSERT_NE(def, nullptr) << "no exact link";
  EXPECT_TRUE(namesIt(def, spelled, vhdl)) << linkText(def);
  EXPECT_EQ(def->VpiLinkRole(), role);
  EXPECT_EQ(def->VpiInstancePath(), "");
  if (instance.empty()) return;
  const source_link* inst =
      linkTo(c, elaborated, name, vpiOriginShared, instance);
  ASSERT_NE(inst, nullptr) << "no shared link for " << instance;
  EXPECT_EQ(inst->Source_node(), def->Source_node());
  EXPECT_EQ(inst->VpiLinkRole(), role);
}

const char* const kSvDesign =
    "package pkg;\n"
    "  typedef enum logic [1:0] {S_IDLE, S_RUN} state_t;\n"
    "  localparam int PW = 4;\n"
    "endpackage\n"
    "module leaf #(parameter int W = 2)\n"
    "  (input logic [W-1:0] a, output logic [W-1:0] y);\n"
    "  assign y = ~a;\n"
    "endmodule\n"
    "module top import pkg::*; (input logic clk, input logic [3:0] din,\n"
    "                           output logic [3:0] dout);\n"
    "  typedef logic [3:0] nib_t;\n"
    "  nib_t n_net;\n"
    "  logic [3:0] r_var;\n"
    "  state_t st;\n"
    "  localparam int LP = 3;\n"
    "  function automatic logic [3:0] f_inc(input logic [3:0] v);\n"
    "    return v + 4'd1;\n"
    "  endfunction\n"
    "  task automatic t_nop(); endtask\n"
    "  assign n_net = f_inc(din);\n"
    "  always_ff @(posedge clk) r_var <= n_net;\n"
    "  initial st = S_IDLE;\n"
    "  for (genvar i = 0; i < 2; i++) begin : g_blk\n"
    "    leaf #(.W(4)) u_g (.a(din), .y());\n"
    "  end\n"
    "  leaf #(.W(4)) u_a (.a(r_var), .y(dout));\n"
    "  leaf u_b (.a(r_var[1:0]), .y());\n"
    "endmodule\n";

TEST(SourceViewLinks, SvDeclarations) {
  Compiled c({{"d.sv", kSvDesign}}, {"-elabuhdm", "-top", "top"});
  checkInvariants(c);
  checkRoundTrip(c);
  expectDefAndInstance(c, T::uhdmport, "clk", "work@top", vpiRoleConnection,
                       "clk");
  expectDefAndInstance(c, T::uhdmlogic_net, "din", "work@top",
                       vpiRoleDeclaration, "din");
  // A net of a user type in the definition is a variable once elaborated.
  expectDefAndInstance(c, T::uhdmlogic_net, "n_net", "work@top",
                       vpiRoleDeclaration, "n_net", false, T::uhdmlogic_var);
  expectDefAndInstance(c, T::uhdmparameter, "LP", "work@top",
                       vpiRoleDeclaration, "LP");
  expectDefAndInstance(c, T::uhdmfunction, "f_inc", "work@top",
                       vpiRoleDeclaration, "f_inc");
  expectDefAndInstance(c, T::uhdmtask, "t_nop", "work@top", vpiRoleDeclaration,
                       "t_nop");
  // The elaborated variable.
  const source_link* rv =
      linkTo(c, T::uhdmlogic_var, "r_var", vpiOriginShared, "work@top");
  ASSERT_NE(rv, nullptr);
  EXPECT_TRUE(namesIt(rv, "r_var")) << linkText(rv);
  // A package and its parameter: the package is its own scope.
  expectDefAndInstance(c, T::uhdmpackage, "pkg", "pkg", vpiRoleDesignUnit,
                       "pkg");
  expectDefAndInstance(c, T::uhdmparameter, "PW", "pkg", vpiRoleDeclaration,
                       "PW");
  // The modules.
  const source_link* top = definitionLink(c, "work@top");
  ASSERT_NE(top, nullptr);
  EXPECT_TRUE(namesIt(top, "top"));
  EXPECT_EQ(top->VpiLinkRole(), vpiRoleDesignUnit);
  EXPECT_EQ(textOf(top->Source_node()).substr(0, 10), "module top");
  const source_link* leaf = definitionLink(c, "work@leaf");
  ASSERT_NE(leaf, nullptr);
  EXPECT_TRUE(namesIt(leaf, "leaf"));
}

TEST(SourceViewLinks, SvTypesAndEnumLiterals) {
  Compiled c({{"d.sv", kSvDesign}}, {"-elabuhdm", "-top", "top"});
  checkInvariants(c);
  const source_link* idle =
      linkTo(c, T::uhdmenum_const, "S_IDLE", vpiOriginExact);
  ASSERT_NE(idle, nullptr);
  EXPECT_TRUE(namesIt(idle, "S_IDLE")) << linkText(idle);
  const source_link* run =
      linkTo(c, T::uhdmenum_const, "S_RUN", vpiOriginExact);
  ASSERT_NE(run, nullptr);
  EXPECT_TRUE(namesIt(run, "S_RUN")) << linkText(run);
  // An enumeration type is its typedef.
  const auto st = linksTo(c, T::uhdmenum_typespec, "pkg::state_t");
  ASSERT_FALSE(st.empty());
  for (const source_link* l : st) {
    EXPECT_TRUE(namesIt(l, "state_t")) << linkText(l);
    EXPECT_EQ(l->VpiLinkRole(), vpiRoleDeclaration);
  }
  // A vector type is located at its data type: its link contains it in the
  // typedef.
  const auto nib = linksTo(c, T::uhdmlogic_typespec, "nib_t");
  ASSERT_FALSE(nib.empty());
  for (const source_link* l : nib) {
    EXPECT_TRUE(namesIt(l, "nib_t")) << linkText(l);
    EXPECT_EQ(l->VpiOriginKind(), vpiOriginContaining);
    EXPECT_EQ(textOf(l->Source_node()), "typedef logic [3:0] nib_t;");
  }
}

TEST(SourceViewLinks, SvStatementsAreContained) {
  Compiled c({{"d.sv", kSvDesign}}, {"-elabuhdm", "-top", "top"});
  checkInvariants(c);
  std::set<std::string> assigns, always, initials, params;
  for (const source_link* l : c.links()) {
    const std::string text(textOf(l->Source_node()));
    switch (l->Linked_object()->UhdmType()) {
      case T::uhdmcont_assign:
        EXPECT_EQ(l->VpiLinkRole(), vpiRoleStatement);
        assigns.insert(text);
        break;
      case T::uhdmalways:
        EXPECT_EQ(l->VpiLinkRole(), vpiRoleStatement);
        always.insert(text);
        break;
      case T::uhdminitial:
        EXPECT_EQ(l->VpiLinkRole(), vpiRoleStatement);
        initials.insert(text);
        break;
      case T::uhdmparam_assign:
        EXPECT_EQ(l->VpiLinkRole(), vpiRoleParamOverride);
        params.insert(text);
        break;
      default:
        break;
    }
  }
  EXPECT_EQ(assigns, (std::set<std::string>{"assign n_net = f_inc(din);",
                                            "assign y = ~a;"}));
  EXPECT_EQ(
      always,
      (std::set<std::string>{"always_ff @(posedge clk) r_var <= n_net;"}));
  EXPECT_EQ(initials, (std::set<std::string>{"initial st = S_IDLE;"}));
  EXPECT_TRUE(params.count("localparam int LP = 3;")) << params.size();
  EXPECT_TRUE(params.count("parameter int W = 2")) << params.size();
}

TEST(SourceViewLinks, SvSharedDefinition) {
  // One definition, four instances: each instance's objects link to the
  // definition's text, named by their instance.
  Compiled c({{"d.sv", kSvDesign}}, {"-elabuhdm", "-top", "top"});
  checkInvariants(c);
  const std::set<std::string> instances{"work@top.u_a", "work@top.u_b",
                                        "work@top.g_blk[0].u_g",
                                        "work@top.g_blk[1].u_g"};
  for (std::string_view name : {"a", "y"}) {
    SCOPED_TRACE(std::string(name));
    std::set<std::string> seen;
    const source_link* def = linkTo(c, T::uhdmlogic_net, name, vpiOriginExact);
    ASSERT_NE(def, nullptr);
    for (const source_link* l : linksTo(c, T::uhdmlogic_net, name)) {
      if (l->VpiOriginKind() != vpiOriginShared) continue;
      EXPECT_EQ(l->Source_node(), def->Source_node());
      seen.emplace(l->VpiInstancePath());
    }
    EXPECT_EQ(seen, instances);
  }
  // The parameter W: one node, four instances.
  std::set<std::string> seen;
  for (const source_link* l : linksTo(c, T::uhdmparameter, "W"))
    if (l->VpiOriginKind() == vpiOriginShared) {
      EXPECT_TRUE(namesIt(l, "W"));
      seen.emplace(l->VpiInstancePath());
    }
  EXPECT_EQ(seen, instances);
}

TEST(SourceViewLinks, SvInstancesAndGenerate) {
  Compiled c({{"d.sv", kSvDesign}}, {"-elabuhdm", "-top", "top"});
  checkInvariants(c);
  // An elaborated instance links to its instance text.
  for (std::string_view name : {"u_a", "u_b"}) {
    SCOPED_TRACE(std::string(name));
    bool found = false;
    for (const source_link* l : linksTo(c, T::uhdmmodule_inst, name)) {
      found = true;
      EXPECT_EQ(l->VpiLinkRole(), vpiRoleInstance);
      EXPECT_EQ(l->Source_node()->VpiSourceKind(), vpiSrcSvInstance);
      EXPECT_EQ(l->Source_node()->VpiName(), name);
    }
    EXPECT_TRUE(found);
  }
  // Both generate iterations contain the labelled block.
  std::set<std::string> scopes;
  for (const source_link* l : c.links()) {
    if (l->Linked_object()->UhdmType() != T::uhdmgen_scope_array) continue;
    EXPECT_EQ(l->Source_node()->VpiSourceKind(), vpiSrcSvGenerate);
    EXPECT_EQ(l->Source_node()->VpiName(), "g_blk");
    EXPECT_EQ(l->VpiLinkRole(), vpiRoleInstance);
    scopes.emplace(l->Linked_object()->VpiName());
  }
  EXPECT_EQ(scopes, (std::set<std::string>{"g_blk[0]", "g_blk[1]"}));
  // A port connection of an instance: its connection text.
  std::set<std::string> conns;
  for (const source_link* l : linksTo(c, T::uhdmport, "a"))
    if (l->Source_node()->VpiSourceKind() == vpiSrcSvNamedConn) {
      EXPECT_EQ(l->VpiLinkRole(), vpiRoleConnection);
      conns.emplace(textOf(l->Source_node()));
    }
  EXPECT_EQ(conns,
            (std::set<std::string>{".a(din)", ".a(r_var)", ".a(r_var[1:0])"}));
  // The definition's instance statement.
  const source_link* ref = linkTo(c, T::uhdmref_module, "u_a", vpiOriginExact);
  ASSERT_NE(ref, nullptr);
  EXPECT_TRUE(namesIt(ref, "u_a"));
  EXPECT_EQ(ref->VpiLinkRole(), vpiRoleInstance);
}

TEST(SourceViewLinks, SvParameterOverrideOfOneInstance) {
  // An elaborated instance leads to its instance text, and from there to
  // its own parameter override.
  Compiled c({{"d.sv", kSvDesign}}, {"-elabuhdm", "-top", "top"});
  checkInvariants(c);
  const source_link* ua =
      linkTo(c, T::uhdmmodule_inst, "u_a", vpiOriginShared, "work@top.u_a");
  ASSERT_NE(ua, nullptr);
  const source_node* inst = ua->Source_node();
  EXPECT_EQ(textOf(inst), "u_a (.a(r_var), .y(dout))");
  const source_node* stmt = parentNode(inst);
  ASSERT_NE(stmt, nullptr);
  EXPECT_EQ(stmt->VpiSourceKind(), vpiSrcSvInstantiation);
  const auto overrides = children(stmt, vpiSrcSvNamedParam);
  ASSERT_EQ(overrides.size(), 1u);
  EXPECT_EQ(overrides[0]->VpiName(), "W");
  EXPECT_EQ(textOf(overrides[0]), ".W(4)");
  // u_b overrides nothing.
  const source_link* ub =
      linkTo(c, T::uhdmmodule_inst, "u_b", vpiOriginShared, "work@top.u_b");
  ASSERT_NE(ub, nullptr);
  ASSERT_NE(parentNode(ub->Source_node()), nullptr);
  EXPECT_TRUE(
      children(parentNode(ub->Source_node()), vpiSrcSvNamedParam).empty());
}

TEST(SourceViewLinks, SvMacroBuiltDeclaration) {
  const std::string sv =
      "`define DECL(n) logic [3:0] n;\n"
      "`define MULTI(x) \\\n"
      "  logic [x-1:0] m_``x; \\\n"
      "  logic [x-1:0] k_``x;\n"
      "`define W 4\n"
      "module top;\n"
      "  `DECL(d_one)\n"
      "  `MULTI(2)\n"
      "  logic [`W-1:0] plain;\n"
      "endmodule\n";
  Compiled c({{"m.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("m.sv");
  ASSERT_NE(f, nullptr);
  // A declaration a one-line macro builds: its links are the macro's, on
  // the expansion.
  bool dOne = false;
  for (const source_link* l : c.links()) {
    if (l->Linked_object()->VpiName() != "d_one") continue;
    dOne = true;
    EXPECT_EQ(l->VpiOriginKind(), vpiOriginMacro);
    EXPECT_EQ(textOf(l->Source_node()), "`DECL(d_one)");
  }
  EXPECT_TRUE(dOne);
  // One a multi-line macro builds: its links lead to the definition.
  for (std::string_view name : {"m_2", "k_2"}) {
    SCOPED_TRACE(std::string(name));
    bool found = false;
    for (const source_link* l : c.links()) {
      if (l->Linked_object()->VpiName() != name) continue;
      found = true;
      EXPECT_EQ(l->VpiOriginKind(), vpiOriginMacro);
      const source_node* n = l->Source_node();
      const auto* def = findRegion(f, vpiSrcMacroDefinition, "MULTI");
      ASSERT_NE(def, nullptr);
      EXPECT_LE(def->VpiStartOffset(), n->VpiStartOffset());
      EXPECT_LE(n->VpiEndOffset(), def->VpiEndOffset());
    }
    EXPECT_TRUE(found);
  }
  // A declaration that only uses a macro in its range keeps an exact link
  // on its name.
  const source_link* plain =
      linkTo(c, T::uhdmlogic_net, "plain", vpiOriginExact);
  ASSERT_NE(plain, nullptr);
  EXPECT_TRUE(namesIt(plain, "plain"));
}

TEST(SourceViewLinks, SvIncludedDeclaration) {
  const std::string inc = "logic [1:0] from_inc;\nassign from_inc = 2'd1;\n";
  const std::string sv =
      "module top;\n"
      "`include \"decls.svh\"\n"
      "  logic own;\n"
      "endmodule\n";
  Compiled c({{"decls.svh", inc, false}, {"top.sv", sv}},
             {"-elabuhdm", "+incdir+@DIR@"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* fi = c.file("decls.svh");
  ASSERT_NE(fi, nullptr);
  const source_link* l =
      linkTo(c, T::uhdmlogic_net, "from_inc", vpiOriginExact);
  ASSERT_NE(l, nullptr);
  EXPECT_EQ(l->Source_node()->Source_file(), fi);
  EXPECT_TRUE(namesIt(l, "from_inc"));
  EXPECT_EQ(l->Source_node()->VpiStartOffset(), inc.find("from_inc"));
  const source_link* own = linkTo(c, T::uhdmlogic_net, "own", vpiOriginExact);
  ASSERT_NE(own, nullptr);
  EXPECT_EQ(own->Source_node()->Source_file(), c.file("top.sv"));
}

// A node that an `include ends in -- a module whose endmodule is in the
// included file, an assignment whose last operand is -- ends in the file it
// starts in, with its last token there (#3239): its span ended at the end
// token's line and column in the other file (line 4 of a 3-line top.sv, an
// end before the start in mid.sv).
TEST(SourceViewLinks, SvIncludeEndsNode) {
  Compiled c(
      {{"tail.svh", "  wire c;\n  assign c =\n     a;\nendmodule\n", false},
       {"op.svh", "\n      a;\n", false},
       {"top.sv",
        "module top(input a, output b);\n"
        "  assign b = a;\n"
        "`include \"tail.svh\"\n"},
       {"mid.sv",
        "module mid(input a, output b);\n"
        "  assign b = a &\n"
        "`include \"op.svh\"\n"
        "endmodule\n"}},
      {"+incdir+@DIR@"}, false);
  ASSERT_TRUE(c.ok());
  const UHDM::module_inst* top = nullptr;
  const UHDM::module_inst* mid = nullptr;
  ASSERT_NE(c.design()->AllModules(), nullptr);
  for (const UHDM::module_inst* m : *c.design()->AllModules()) {
    if (m->VpiDefName() == "work@top") top = m;
    if (m->VpiDefName() == "work@mid") mid = m;
  }
  ASSERT_NE(top, nullptr);
  ASSERT_NE(mid, nullptr);
  auto endsWith = [](std::string_view s, std::string_view suffix) {
    return s.size() >= suffix.size() &&
           s.substr(s.size() - suffix.size()) == suffix;
  };
  // top ends with `assign b = a;`.
  EXPECT_TRUE(endsWith(top->VpiFile(), "top.sv")) << top->VpiFile();
  EXPECT_EQ(top->VpiEndLineNo(), 2u);
  EXPECT_EQ(top->VpiEndColumnNo(), 16u);
  // `assign b = a &` ends at the `&`.
  ASSERT_NE(mid->Cont_assigns(), nullptr);
  ASSERT_EQ(mid->Cont_assigns()->size(), 1u);
  const UHDM::cont_assign* ca = mid->Cont_assigns()->front();
  EXPECT_TRUE(endsWith(ca->VpiFile(), "mid.sv")) << ca->VpiFile();
  EXPECT_EQ(ca->VpiLineNo(), 2u);
  EXPECT_EQ(ca->VpiEndLineNo(), 2u);
  EXPECT_EQ(ca->VpiEndColumnNo(), 17u);
}

TEST(SourceViewLinks, VhdlKinds) {
  const std::string vhdl =
      "library ieee;\n"
      "use ieee.std_logic_1164.all;\n"
      "package Cfg_Pkg is\n"
      "  constant Pkg_C : natural := 3;\n"
      "end package;\n"
      "entity Ctr is\n"
      "  generic (Width : natural := 4);\n"
      "  port (Clk : in std_logic; Q : out std_logic_vector(Width - 1 downto "
      "0));\n"
      "end entity;\n"
      "architecture Rtl of Ctr is\n"
      "  type State_T is (St_Idle, St_Run);\n"
      "  signal Count : std_logic_vector(Width - 1 downto 0);\n"
      "  signal State : State_T;\n"
      "  constant Max_C : natural := 7;\n"
      "  function Inv(X : std_logic) return std_logic is\n"
      "  begin\n"
      "    return not X;\n"
      "  end function;\n"
      "  procedure Do_Nothing is begin null; end procedure;\n"
      "begin\n"
      "  P_Count : process (Clk)\n"
      "    variable V_Tmp : natural;\n"
      "  begin\n"
      "    if rising_edge(Clk) then\n"
      "      Count(0) <= Inv(Count(0));\n"
      "      State <= St_Run;\n"
      "    end if;\n"
      "  end process P_Count;\n"
      "  Q <= Count;\n"
      "  G_Loop : for I in 0 to 1 generate\n"
      "    signal T_Sig : std_logic;\n"
      "  begin\n"
      "    T_Sig <= Clk;\n"
      "  end generate G_Loop;\n"
      "end architecture;\n";
  Compiled c({{"ctr.vhd", vhdl}}, {"-elabuhdm", "-top", "Ctr"});
  checkInvariants(c);
  checkRoundTrip(c);
  // UHDM names are lowercase; the nodes keep the spelling.
  expectDefAndInstance(c, T::uhdmport, "clk", "work@ctr", vpiRoleConnection,
                       "Clk", true);
  expectDefAndInstance(c, T::uhdmlogic_net, "count", "work@ctr",
                       vpiRoleDeclaration, "Count", true);
  expectDefAndInstance(c, T::uhdmparameter, "width", "work@ctr",
                       vpiRoleDeclaration, "Width", true);
  expectDefAndInstance(c, T::uhdmparameter, "max_c", "work@ctr",
                       vpiRoleDeclaration, "Max_C", true);
  expectDefAndInstance(c, T::uhdmfunction, "inv", "work@ctr",
                       vpiRoleDeclaration, "Inv", true);
  for (const source_link* l : linksTo(c, T::uhdmlogic_net, "count"))
    EXPECT_EQ(textOf(l->Source_node()), "Count");
  // The entity.
  const source_link* ent =
      linkTo(c, T::uhdmmodule_inst, "work@ctr", vpiOriginExact);
  ASSERT_NE(ent, nullptr);
  EXPECT_EQ(ent->Source_node()->VpiSourceKind(), vpiSrcVhdlEntity);
  EXPECT_TRUE(namesIt(ent, "Ctr"));
  // The process, the concurrent assignment and the generate scopes contain
  // their objects.
  bool process = false, assign = false;
  std::set<std::string> scopes;
  for (const source_link* l : c.links()) {
    const source_node* n = l->Source_node();
    switch (l->Linked_object()->UhdmType()) {
      case T::uhdmalways:
        process = true;
        EXPECT_EQ(n->VpiSourceKind(), vpiSrcVhdlProcess);
        EXPECT_EQ(n->VpiName(), "P_Count");
        break;
      case T::uhdmcont_assign:
        if (textOf(n).substr(0, 4) == "Q <=") {
          assign = true;
          EXPECT_EQ(textOf(n), "Q <= Count;");
          EXPECT_EQ(n->VpiName(), "");  // not labeled
        }
        break;
      case T::uhdmgen_scope_array:
        EXPECT_EQ(n->VpiName(), "G_Loop");
        scopes.emplace(l->Linked_object()->VpiName());
        break;
      default:
        break;
    }
  }
  EXPECT_TRUE(process);
  EXPECT_TRUE(assign);
  EXPECT_EQ(scopes, (std::set<std::string>{"g_loop[0]", "g_loop[1]"}));
  // The enumeration type.
  bool type = false;
  for (const source_link* l : linksTo(c, T::uhdmenum_typespec, "state_t")) {
    type = true;
    EXPECT_TRUE(namesIt(l, "State_T", true)) << linkText(l);
  }
  EXPECT_TRUE(type);
  // The variable of the process.
  bool var = false;
  for (const source_link* l : c.links())
    if (l->Linked_object()->VpiName() == "v_tmp") {
      var = true;
      EXPECT_TRUE(namesIt(l, "V_Tmp", true)) << linkText(l);
    }
  EXPECT_TRUE(var);
  // The package and its constant.
  bool pkg = false;
  for (const source_link* l : linksTo(c, T::uhdmpackage, "cfg_pkg")) {
    pkg = true;
    EXPECT_EQ(l->Source_node()->VpiSourceKind(), vpiSrcVhdlPackage);
    EXPECT_EQ(l->VpiLinkRole(), vpiRoleDesignUnit);
  }
  EXPECT_TRUE(pkg);
  // A VHDL package is only elaborated: its objects are the package's.
  const source_link* pc =
      linkTo(c, T::uhdmparameter, "pkg_c", vpiOriginShared, "cfg_pkg");
  ASSERT_NE(pc, nullptr);
  EXPECT_TRUE(namesIt(pc, "Pkg_C", true));
  EXPECT_EQ(pc->VpiLinkRole(), vpiRoleDeclaration);
}

TEST(SourceViewLinks, VhdlSharedEntity) {
  const std::string vhdl =
      "entity Leaf is generic (N : natural := 1);\n"
      "  port (A : in bit; Y : out bit); end;\n"
      "architecture R of Leaf is begin Y <= not A; end;\n"
      "entity Top is port (I : in bit; O1, O2 : out bit); end;\n"
      "architecture S of Top is begin\n"
      "  U_One : entity work.Leaf generic map (N => 2) port map (A => I, Y "
      "=> O1);\n"
      "  U_Two : entity work.Leaf port map (I, O2);\n"
      "end;\n";
  Compiled c({{"t.vhd", vhdl}}, {"-elabuhdm", "-top", "Top"});
  checkInvariants(c);
  checkRoundTrip(c);
  for (std::string_view name : {"a", "y"}) {
    SCOPED_TRACE(std::string(name));
    const source_link* def = linkTo(c, T::uhdmlogic_net, name, vpiOriginExact);
    ASSERT_NE(def, nullptr);
    std::set<std::string> seen;
    for (const source_link* l : linksTo(c, T::uhdmlogic_net, name))
      if (l->VpiOriginKind() == vpiOriginShared) {
        EXPECT_EQ(l->Source_node(), def->Source_node());
        seen.emplace(l->VpiInstancePath());
      }
    EXPECT_EQ(seen,
              (std::set<std::string>{"work@top.u_one", "work@top.u_two"}));
  }
  // The instances, on their own statements, with the case written.
  for (auto [name, spelled] :
       {std::pair{"u_one", "U_One"}, std::pair{"u_two", "U_Two"}}) {
    bool found = false;
    for (const source_link* l : linksTo(c, T::uhdmmodule_inst, name)) {
      found = true;
      EXPECT_EQ(l->Source_node()->VpiSourceKind(), vpiSrcVhdlInstance);
      EXPECT_EQ(l->Source_node()->VpiName(), spelled);
      EXPECT_EQ(l->VpiLinkRole(), vpiRoleInstance);
    }
    EXPECT_TRUE(found) << name;
  }
  // The generic override of one instance, from its instance node.
  const source_link* one =
      linkTo(c, T::uhdmmodule_inst, "u_one", vpiOriginShared, "work@top.u_one");
  ASSERT_NE(one, nullptr);
  const auto maps = children(one->Source_node(), vpiSrcVhdlGenericMap);
  ASSERT_EQ(maps.size(), 1u);
  const auto assoc = children(maps[0], vpiSrcVhdlNamedAssoc);
  ASSERT_EQ(assoc.size(), 1u);
  EXPECT_EQ(textOf(assoc[0]), "N => 2");
  const source_link* two =
      linkTo(c, T::uhdmmodule_inst, "u_two", vpiOriginShared, "work@top.u_two");
  ASSERT_NE(two, nullptr);
  EXPECT_TRUE(children(two->Source_node(), vpiSrcVhdlGenericMap).empty());
}

// A named association of a record aggregate (a tagged_pattern) and a case
// item are not in the source_linked_group: they get no link, and no error
// (#4632). Their expressions are linked.
TEST(SourceViewLinks, VhdlAggregateAssociationNotLinked) {
  const std::string vhdl =
      "entity Tp is port (S : in bit; Q : out bit_vector(3 downto 0)); end;\n"
      "architecture R of Tp is\n"
      "  type Rec_T is record A : bit_vector(3 downto 0); end record;\n"
      "  constant C : Rec_T := (A => (others => '1'));\n"
      "begin\n"
      "  process (S) begin\n"
      "    case S is\n"
      "      when '1' => Q <= C.A;\n"
      "      when others => Q <= (others => '0');\n"
      "    end case;\n"
      "  end process;\n"
      "end;\n";
  Compiled c({{"tp.vhd", vhdl}}, {"-elabuhdm", "-top", "Tp"});
  ASSERT_TRUE(c.ok());
  for (const Error& e : c.errors()->getErrors())
    EXPECT_NE(e.getType(), ErrorDefinition::UHDM_WRONG_OBJECT_TYPE);
  checkInvariants(c);
  for (const source_link* l : c.links()) {
    EXPECT_NE(l->Linked_object()->UhdmType(), T::uhdmtagged_pattern);
    EXPECT_NE(l->Linked_object()->UhdmType(), T::uhdmcase_item);
  }
  EXPECT_NE(linkTo(c, T::uhdmparameter, "c", vpiOriginExact), nullptr);
}

TEST(SourceViewLinks, VhdlInstanceOfSvModule) {
  const std::string leaf =
      "module sv_leaf (input logic a, output logic y);\n  assign y = a;\n"
      "endmodule\n";
  const std::string top =
      "library ieee;\nuse ieee.std_logic_1164.all;\n"
      "entity T is port (I : in std_logic; O : out std_logic); end;\n"
      "architecture R of T is begin\n"
      "  U_Sv : entity work.sv_leaf port map (a => I, y => O);\nend;\n";
  Compiled c({{"t.vhd", top}, {"sv_leaf.sv", leaf}},
             {"-elabuhdm", "-top", "T"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* bind = c.file("vhdl_sv_bind.sv");
  ASSERT_NE(bind, nullptr);
  // The SV module's objects in the VHDL instance link to the SV text, shared
  // with the VHDL path.
  const source_link* y =
      linkTo(c, T::uhdmlogic_net, "y", vpiOriginShared, "work@t.u_sv");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->Source_node()->Source_file(), c.file("sv_leaf.sv"));
  EXPECT_TRUE(namesIt(y, "y"));
  // The instance is the VHDL statement.
  bool inst = false;
  for (const source_link* l : linksTo(c, T::uhdmmodule_inst, "u_sv")) {
    inst = true;
    EXPECT_EQ(l->Source_node()->Source_file(), c.file("t.vhd"));
    EXPECT_EQ(l->Source_node()->VpiName(), "U_Sv");
  }
  EXPECT_TRUE(inst);
  // Only the binding module's own objects are synthetic.
  int synthetic = 0;
  for (const source_link* l : c.links())
    if (l->VpiOriginKind() == vpiOriginSynthetic) {
      ++synthetic;
      EXPECT_EQ(l->Source_node()->Source_file(), bind);
    }
  EXPECT_GT(synthetic, 0);
}

}  // namespace
}  // namespace SURELOG::srcview
