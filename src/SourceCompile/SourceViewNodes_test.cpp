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

// Source view, nodes: every record's text is what it claims, names are
// spelled as written (escaped SystemVerilog identifiers, VHDL extended
// identifiers, mixed case), children nest inside their parent and siblings
// do not overlap.

#include <gtest/gtest.h>

#include <algorithm>
#include <cctype>
#include <string>
#include <utility>
#include <vector>

#include "SourceViewTestUtil.h"

namespace SURELOG::srcview {
namespace {

using UHDM::source_file;
using UHDM::source_node;

// The first whole-word spelling of `word` in `text` from `from`.
size_t findWord(std::string_view text, std::string_view word, size_t from) {
  auto isId = [](char ch) {
    return std::isalnum(static_cast<unsigned char>(ch)) || ch == '_' ||
           ch == '$';
  };
  for (size_t p = text.find(word, from); p != std::string_view::npos;
       p = text.find(word, p + 1)) {
    const bool left = p == 0 || !isId(text[p - 1]) || !isId(word.front());
    const bool right = p + word.size() >= text.size() ||
                       !isId(text[p + word.size()]) || !isId(word.back());
    if (left && right) return p;
  }
  return std::string_view::npos;
}

// The node of `kind` named `name` (and with `text`, when given) has exactly
// the name nodes `names`, in order, each at its first spelling after the
// previous one.
void expectNames(const source_file* f, int32_t kind, std::string_view name,
                 const std::vector<std::string>& names,
                 std::string_view text = {}) {
  SCOPED_TRACE(std::string(name));
  const source_node* n = findNode(f, kind, name);
  ASSERT_NE(n, nullptr) << "no node " << kind << " '" << name << "'";
  if (!text.empty()) {
    EXPECT_EQ(textOf(n), text);
  }
  const auto got = nameNodes(n);
  ASSERT_EQ(got.size(), names.size());
  size_t from = 0;
  const std::string_view nodeText = textOf(n);
  for (size_t i = 0; i < names.size(); ++i) {
    EXPECT_EQ(got[i]->VpiName(), names[i]);
    EXPECT_EQ(textOf(got[i]), names[i]);
    const size_t p = findWord(nodeText, names[i], from);
    ASSERT_NE(p, std::string_view::npos);
    EXPECT_EQ(got[i]->VpiStartOffset(), n->VpiStartOffset() + p) << names[i];
    from = p + names[i].size();
  }
}

TEST(SourceViewNodes, SvDeclarationLists) {
  const std::string sv =
      "module top;\n"
      "  typedef logic [3:0] nib_t;\n"
      "  logic a, b, c;\n"
      "  wire w1, w2;\n"
      "  nib_t n1, n2;\n"
      "  localparam int P1 = 1, P2 = 2;\n"
      "  parameter type T1 = int, T2 = bit;\n"
      "  T1 t1;\n"
      "  T2 t2;\n"
      "endmodule\n";
  Compiled c({{"top.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("top.sv");
  ASSERT_NE(f, nullptr);
  expectNames(f, vpiSrcSvVarDecl, "a", {"a", "b", "c"}, "logic a, b, c;");
  expectNames(f, vpiSrcSvNetDecl, "w1", {"w1", "w2"}, "wire w1, w2;");
  expectNames(f, vpiSrcSvNetDecl, "n1", {"n1", "n2"}, "nib_t n1, n2;");
  expectNames(f, vpiSrcSvParamDecl, "P1", {"P1", "P2"},
              "localparam int P1 = 1, P2 = 2;");
  expectNames(f, vpiSrcSvParamDecl, "T1", {"T1", "T2"},
              "parameter type T1 = int, T2 = bit;");
  expectNames(f, vpiSrcSvTypedef, "nib_t", {"nib_t"},
              "typedef logic [3:0] nib_t;");
  // A typedef is one node, not also a variable declaration.
  EXPECT_EQ(findNodes(f, vpiSrcSvVarDecl, "nib_t").size(), 0u);
  EXPECT_EQ(findNodes(f, vpiSrcSvNetDecl, "nib_t").size(), 0u);
}

TEST(SourceViewNodes, SvEnumLiterals) {
  const std::string sv =
      "package pkg;\n"
      "  typedef enum logic [1:0] {IDLE, RUN = 2'd2, DONE} state_t;\n"
      "endpackage\n"
      "module top;\n"
      "  typedef enum {A0, A1} ab_t;\n"
      "  pkg::state_t st;\n"
      "  ab_t ab;\n"
      "endmodule\n";
  Compiled c({{"top.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("top.sv");
  ASSERT_NE(f, nullptr);
  expectNames(f, vpiSrcSvTypedef, "state_t", {"IDLE", "RUN", "DONE", "state_t"},
              "typedef enum logic [1:0] {IDLE, RUN = 2'd2, DONE} state_t;");
  expectNames(f, vpiSrcSvTypedef, "ab_t", {"A0", "A1", "ab_t"});
  // A scoped type reads as a variable declaration; a bare type name as a
  // net's (the parser cannot tell a type from a net type).
  expectNames(f, vpiSrcSvVarDecl, "st", {"st"}, "pkg::state_t st;");
  expectNames(f, vpiSrcSvNetDecl, "ab", {"ab"}, "ab_t ab;");
}

TEST(SourceViewNodes, SvPorts) {
  const std::string sv =
      "module ansi (input logic a, b, output logic [1:0] y, inout wire z);\n"
      "  assign y = {a, b};\n"
      "endmodule\n"
      "module nonansi (a, b, y);\n"
      "  input a, b;\n"
      "  output [1:0] y;\n"
      "  assign y = {a, b};\n"
      "endmodule\n";
  Compiled c({{"top.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("top.sv");
  ASSERT_NE(f, nullptr);
  expectNames(f, vpiSrcSvPortDecl, "a", {"a"}, "input logic a");
  expectNames(f, vpiSrcSvPortDecl, "b", {"b"}, "b");
  expectNames(f, vpiSrcSvPortDecl, "y", {"y"}, "output logic [1:0] y");
  expectNames(f, vpiSrcSvPortDecl, "z", {"z"}, "inout wire z");
  // A non-ANSI declaration names every port it declares.
  const auto in = findNodes(f, vpiSrcSvPortDecl, "a");
  ASSERT_EQ(in.size(), 2u);
  EXPECT_EQ(textOf(in[1]), "input a, b;");
  ASSERT_EQ(nameNodes(in[1]).size(), 2u);
  EXPECT_EQ(nameNodes(in[1])[0]->VpiName(), "a");
  EXPECT_EQ(nameNodes(in[1])[1]->VpiName(), "b");
}

TEST(SourceViewNodes, SvEscapedIdentifiers) {
  // Escaped names, several on one line, one ended by a newline, an escaped
  // module name and instance name; the records after them on the same line
  // stay on their bytes.
  const std::string sv =
      "module \\m$x (input logic \\in.a , output logic y);\n"
      "  wire \\esc+id , \\a.b ; wire after;\n"
      "  wire \\nl*\n"
      "  ; wire tail;\n"
      "  assign \\esc+id = \\in.a ; assign y = \\esc+id ;\n"
      "endmodule\n"
      "module top (input logic i, output logic o);\n"
      "  \\m$x \\u.0 (.\\in.a (i), .y(o)); wire last;\n"
      "endmodule\n";
  Compiled c({{"top.sv", sv}}, {"-elabuhdm", "-top", "top"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("top.sv");
  ASSERT_NE(f, nullptr);
  expectNames(f, vpiSrcSvModule, "m$x", {"\\m$x"});
  expectNames(f, vpiSrcSvPortDecl, "in.a", {"\\in.a"});
  expectNames(f, vpiSrcSvNetDecl, "esc+id", {"\\esc+id", "\\a.b"},
              "wire \\esc+id , \\a.b ;");
  expectNames(f, vpiSrcSvNetDecl, "after", {"after"}, "wire after;");
  expectNames(f, vpiSrcSvNetDecl, "nl*", {"\\nl*"}, "wire \\nl*\n  ;");
  expectNames(f, vpiSrcSvNetDecl, "tail", {"tail"}, "wire tail;");
  expectNames(f, vpiSrcSvNetDecl, "last", {"last"}, "wire last;");
  const auto assigns = findNodes(f, vpiSrcSvContAssign, "");
  ASSERT_EQ(assigns.size(), 2u);
  EXPECT_EQ(textOf(assigns[0]), "assign \\esc+id = \\in.a ;");
  EXPECT_EQ(textOf(assigns[1]), "assign y = \\esc+id ;");
  const source_node* inst = findNode(f, vpiSrcSvInstantiation, "m$x");
  ASSERT_NE(inst, nullptr);
  EXPECT_EQ(textOf(inst), "\\m$x \\u.0 (.\\in.a (i), .y(o));");
  const source_node* u = findNode(f, vpiSrcSvInstance, "u.0");
  ASSERT_NE(u, nullptr);
  EXPECT_EQ(textOf(u), "\\u.0 (.\\in.a (i), .y(o))");
  const source_node* conn = findNode(f, vpiSrcSvNamedConn, "in.a");
  ASSERT_NE(conn, nullptr);
  EXPECT_EQ(textOf(conn), ".\\in.a (i)");
}

TEST(SourceViewNodes, SvGenerateLabels) {
  const std::string sv =
      "module top #(parameter int N = 2, parameter int K = 1);\n"
      "  for (genvar i = 0; i < N; i++) begin : g_for\n"
      "    logic x;\n"
      "  end\n"
      "  if (K == 1) begin : g_if\n"
      "    logic y;\n"
      "  end else begin : g_else\n"
      "    logic z;\n"
      "  end\n"
      "  case (K)\n"
      "    0: begin : g_c0 logic p; end\n"
      "    default: begin : g_cd logic q; end\n"
      "  endcase\n"
      "endmodule\n";
  Compiled c({{"top.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("top.sv");
  ASSERT_NE(f, nullptr);
  const source_node* gfor = findNode(f, vpiSrcSvGenerate, "g_for");
  ASSERT_NE(gfor, nullptr);
  EXPECT_EQ(textOf(gfor).substr(0, 4), "for ");
  EXPECT_EQ(textOf(gfor).substr(textOf(gfor).size() - 3), "end");
  ASSERT_EQ(nameNodes(gfor).size(), 1u);
  EXPECT_EQ(nameNodes(gfor)[0]->VpiStartOffset(), sv.find("g_for"));
  const source_node* gif = findNode(f, vpiSrcSvGenerate, "g_if");
  ASSERT_NE(gif, nullptr);
  EXPECT_EQ(textOf(gif).substr(0, 3), "if ");
  // The declarations in a generate block are inside it.
  const source_node* x = findNode(f, vpiSrcSvVarDecl, "x");
  ASSERT_NE(x, nullptr);
  EXPECT_LE(gfor->VpiStartOffset(), x->VpiStartOffset());
  EXPECT_LE(x->VpiEndOffset(), gfor->VpiEndOffset());
  const source_node* gcase = findNode(f, vpiSrcSvGenerate, "g_c0");
  ASSERT_NE(gcase, nullptr);
  EXPECT_EQ(textOf(gcase).substr(0, 4), "case");
}

TEST(SourceViewNodes, SvSubprogramsAndProcesses) {
  const std::string sv =
      "module top (input logic clk, input logic [7:0] d, output logic [7:0] "
      "q);\n"
      "  function automatic logic [7:0] inc(input logic [7:0] v);\n"
      "    return v + 8'd1;\n"
      "  endfunction\n"
      "  task automatic nop(); endtask\n"
      "  always_ff @(posedge clk) q <= inc(d);\n"
      "  always_comb begin end\n"
      "  initial nop();\n"
      "endmodule\n";
  Compiled c({{"top.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("top.sv");
  ASSERT_NE(f, nullptr);
  expectNames(f, vpiSrcSvFunction, "inc", {"inc"});
  ASSERT_NE(findNode(f, vpiSrcSvFunction, "inc"), nullptr);
  EXPECT_EQ(textOf(findNode(f, vpiSrcSvFunction, "inc")).substr(0, 8),
            "function");
  expectNames(f, vpiSrcSvTask, "nop", {"nop"}, "task automatic nop(); endtask");
  const auto always = findNodes(f, vpiSrcSvAlways, "");
  ASSERT_EQ(always.size(), 2u);
  EXPECT_EQ(textOf(always[0]), "always_ff @(posedge clk) q <= inc(d);");
  EXPECT_EQ(textOf(always[1]), "always_comb begin end");
  const auto initial = findNodes(f, vpiSrcSvInitial, "");
  ASSERT_EQ(initial.size(), 1u);
  EXPECT_EQ(textOf(initial[0]), "initial nop();");
}

TEST(SourceViewNodes, SvDesignUnits) {
  const std::string sv =
      "interface bus_if; logic v; modport m (input v); endinterface\n"
      "program prg; endprogram\n"
      "package pk; localparam int P = 1; endpackage\n"
      "primitive inv_p (output o, input i); table 0 : 1; 1 : 0; endtable "
      "endprimitive\n"
      "class cls; int x; endclass\n"
      "module top; import pk::*; bus_if b(); endmodule\n";
  Compiled c({{"top.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("top.sv");
  ASSERT_NE(f, nullptr);
  expectNames(f, vpiSrcSvInterface, "bus_if", {"bus_if"},
              "interface bus_if; logic v; modport m (input v); endinterface");
  expectNames(f, vpiSrcSvProgram, "prg", {"prg"}, "program prg; endprogram");
  expectNames(f, vpiSrcSvPackage, "pk", {"pk"},
              "package pk; localparam int P = 1; endpackage");
  expectNames(f, vpiSrcSvPrimitive, "inv_p", {"inv_p"});
  expectNames(f, vpiSrcSvClass, "cls", {"cls"}, "class cls; int x; endclass");
  expectNames(f, vpiSrcSvModule, "top", {"top"},
              "module top; import pk::*; bus_if b(); endmodule");
  const auto imports = findNodes(f, vpiSrcSvImport, "");
  ASSERT_EQ(imports.size(), 1u);
  EXPECT_EQ(textOf(imports[0]), "import pk::*;");
}

TEST(SourceViewNodes, SvInstancesAndConnections) {
  const std::string sv =
      "module leaf #(parameter int W = 1, parameter int D = 0)\n"
      "  (input logic [W-1:0] a, output logic [W-1:0] y);\n"
      "  assign y = a;\n"
      "endmodule\n"
      "module top (input logic [3:0] a, output logic [3:0] y1, y2, y3, y4);\n"
      "  leaf #(.W(4), .D(1)) u_named (.a(a), .y(y1));\n"
      "  leaf #(4, 2) u_ordered (a, y2), u_second (a, y3);\n"
      "  leaf #(.W(4)) u_dot (.a, .y(y4));\n"
      "endmodule\n";
  Compiled c({{"top.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("top.sv");
  ASSERT_NE(f, nullptr);
  const auto insts = findNodes(f, vpiSrcSvInstantiation, "leaf");
  ASSERT_EQ(insts.size(), 3u);
  EXPECT_EQ(textOf(insts[0]), "leaf #(.W(4), .D(1)) u_named (.a(a), .y(y1));");
  EXPECT_EQ(textOf(insts[1]),
            "leaf #(4, 2) u_ordered (a, y2), u_second (a, y3);");
  expectNames(f, vpiSrcSvInstance, "u_named", {"u_named"},
              "u_named (.a(a), .y(y1))");
  expectNames(f, vpiSrcSvInstance, "u_ordered", {"u_ordered"},
              "u_ordered (a, y2)");
  expectNames(f, vpiSrcSvInstance, "u_second", {"u_second"},
              "u_second (a, y3)");
  ASSERT_NE(findNode(f, vpiSrcSvNamedParam, "W"), nullptr);
  EXPECT_EQ(textOf(findNode(f, vpiSrcSvNamedParam, "W")), ".W(4)");
  ASSERT_NE(findNode(f, vpiSrcSvNamedParam, "D"), nullptr);
  EXPECT_EQ(textOf(findNode(f, vpiSrcSvNamedParam, "D")), ".D(1)");
  const auto ordered = findNodes(f, vpiSrcSvOrderedParam, "");
  ASSERT_EQ(ordered.size(), 2u);
  EXPECT_EQ(textOf(ordered[0]), "4");
  EXPECT_EQ(textOf(ordered[1]), "2");
  const auto oconn = findNodes(f, vpiSrcSvOrderedConn, "");
  ASSERT_EQ(oconn.size(), 4u);
  EXPECT_EQ(textOf(oconn[0]), "a");
  EXPECT_EQ(textOf(oconn[1]), "y2");
  EXPECT_EQ(textOf(oconn[3]), "y3");
  const auto dot = findNodes(f, vpiSrcSvDotNameConn, "a");
  ASSERT_EQ(dot.size(), 1u);
  EXPECT_EQ(textOf(dot[0]), ".a");
  const auto named = findNodes(f, vpiSrcSvNamedConn, "y");
  ASSERT_EQ(named.size(), 2u);
  EXPECT_EQ(textOf(named[0]), ".y(y1)");
  EXPECT_EQ(textOf(named[1]), ".y(y4)");
}

TEST(SourceViewNodes, VhdlNamesAsWritten) {
  // Mixed case, extended identifiers, several names in one declaration.
  const std::string vhdl =
      "library IEEE;\n"
      "use IEEE.Std_Logic_1164.all;\n"
      "entity My_Ent is\n"
      "  generic (G_One, G_Two : natural := 1);\n"
      "  port (\\In Port\\ : in std_logic; Out_P, Out_Q : out std_logic);\n"
      "end entity My_Ent;\n"
      "architecture Rtl_A of My_Ent is\n"
      "  signal \\Weird Sig\\, Plain_S : std_logic;\n"
      "  constant K_A, K_B : natural := 3;\n"
      "  type Mode_T is (M_Off, M_On);\n"
      "begin\n"
      "  \\Weird Sig\\ <= \\In Port\\;\n"
      "  Plain_S <= \\Weird Sig\\;\n"
      "  Out_P <= Plain_S;\n"
      "  Out_Q <= \\In Port\\;\n"
      "end architecture Rtl_A;\n";
  Compiled c({{"e.vhd", vhdl}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("e.vhd");
  ASSERT_NE(f, nullptr);
  expectNames(f, vpiSrcVhdlEntity, "My_Ent", {"My_Ent"});
  expectNames(f, vpiSrcVhdlArchitecture, "Rtl_A", {"Rtl_A"});
  expectNames(f, vpiSrcVhdlGenericDecl, "G_One", {"G_One"},
              "G_One, G_Two : natural := 1");
  expectNames(f, vpiSrcVhdlPortDecl, "\\In Port\\", {"\\In Port\\"},
              "\\In Port\\ : in std_logic");
  expectNames(f, vpiSrcVhdlPortDecl, "Out_P", {"Out_P"},
              "Out_P, Out_Q : out std_logic");
  expectNames(f, vpiSrcVhdlSignalDecl, "\\Weird Sig\\", {"\\Weird Sig\\"},
              "signal \\Weird Sig\\, Plain_S : std_logic;");
  expectNames(f, vpiSrcVhdlConstantDecl, "K_A", {"K_A"},
              "constant K_A, K_B : natural := 3;");
  expectNames(f, vpiSrcVhdlTypeDecl, "Mode_T", {"Mode_T"},
              "type Mode_T is (M_Off, M_On);");
  const auto assigns = assignsTo(f, vpiSrcVhdlConcurrentAssign, "Out_P");
  ASSERT_EQ(assigns.size(), 1u);
  EXPECT_EQ(textOf(assigns[0]), "Out_P <= Plain_S;");
  const source_node* lib = findNode(f, vpiSrcVhdlLibraryClause, "IEEE");
  ASSERT_NE(lib, nullptr);
  EXPECT_EQ(textOf(lib), "library IEEE;");
  const source_node* use =
      findNode(f, vpiSrcVhdlUseClause, "IEEE.Std_Logic_1164.all");
  ASSERT_NE(use, nullptr);
  EXPECT_EQ(textOf(use), "use IEEE.Std_Logic_1164.all;");
}

TEST(SourceViewNodes, VhdlStructure) {
  const std::string vhdl =
      "entity Leaf is\n"
      "  generic (W : natural := 2);\n"
      "  port (A : in bit_vector(W - 1 downto 0); Y : out bit_vector(W - 1 "
      "downto 0));\n"
      "end;\n"
      "architecture R of Leaf is begin Y <= A; end;\n"
      "entity Top is port (I : in bit_vector(0 to 3); O : out "
      "bit_vector(0 to 3)); end;\n"
      "architecture S of Top is\n"
      "  component Leaf is generic (W : natural); port (A : in "
      "bit_vector(W - 1 downto 0); Y : out bit_vector(W - 1 downto 0)); end "
      "component;\n"
      "  procedure Nop is begin null; end procedure;\n"
      "begin\n"
      "  U_Named : entity work.Leaf generic map (W => 4) port map (A => I, Y "
      "=> O);\n"
      "  P_Main : process (I)\n"
      "    variable V : natural;\n"
      "  begin\n"
      "    V := 1;\n"
      "  end process P_Main;\n"
      "  B_Blk : block begin end block B_Blk;\n"
      "  G_Gen : for K in 0 to 1 generate\n"
      "  begin end generate G_Gen;\n"
      "end;\n"
      "configuration Cfg of Top is for S end for; end configuration;\n"
      "package Pk is constant C : natural := 1; end package;\n"
      "package body Pk is end package body;\n";
  Compiled c({{"t.vhd", vhdl}}, {"-elabuhdm", "-top", "Top"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("t.vhd");
  ASSERT_NE(f, nullptr);
  expectNames(f, vpiSrcVhdlComponent, "Leaf", {"Leaf"});
  expectNames(f, vpiSrcVhdlSubprogram, "Nop", {"Nop"},
              "procedure Nop is begin null; end procedure;");
  expectNames(f, vpiSrcVhdlInstance, "U_Named", {"U_Named"},
              "U_Named : entity work.Leaf generic map (W => 4) port map (A "
              "=> I, Y => O);");
  const source_node* gm = findNode(f, vpiSrcVhdlGenericMap, "");
  ASSERT_NE(gm, nullptr);
  EXPECT_EQ(textOf(gm), "generic map (W => 4)");
  const source_node* pm = findNode(f, vpiSrcVhdlPortMap, "");
  ASSERT_NE(pm, nullptr);
  EXPECT_EQ(textOf(pm), "port map (A => I, Y => O)");
  const source_node* assocA = findNode(f, vpiSrcVhdlNamedAssoc, "A");
  ASSERT_NE(assocA, nullptr);
  EXPECT_EQ(textOf(assocA), "A => I");
  expectNames(f, vpiSrcVhdlProcess, "P_Main", {"P_Main"});
  expectNames(f, vpiSrcVhdlVariableDecl, "V", {"V"}, "variable V : natural;");
  expectNames(f, vpiSrcVhdlBlock, "B_Blk", {"B_Blk"},
              "B_Blk : block begin end block B_Blk;");
  expectNames(f, vpiSrcVhdlGenerate, "G_Gen", {"G_Gen"},
              "G_Gen : for K in 0 to 1 generate\n  begin end generate G_Gen;");
  expectNames(f, vpiSrcVhdlConfiguration, "Cfg", {"Cfg"},
              "configuration Cfg of Top is for S end for; end "
              "configuration;");
  expectNames(f, vpiSrcVhdlPackage, "Pk", {"Pk"},
              "package Pk is constant C : natural := 1; end package;");
  expectNames(f, vpiSrcVhdlPackageBody, "Pk", {"Pk"},
              "package body Pk is end package body;");
  // Ranges, in both directions.
  std::vector<std::string> texts;
  for (const source_node* r : findNodes(f, vpiSrcVhdlRange, ""))
    texts.emplace_back(textOf(r));
  EXPECT_NE(std::find(texts.begin(), texts.end(), "0 to 3"), texts.end());
  EXPECT_NE(std::find(texts.begin(), texts.end(), "W - 1 downto 0"),
            texts.end());
  EXPECT_NE(std::find(texts.begin(), texts.end(), "0 to 1"), texts.end());
}

// Every identifier of a file, in order: the name and reference nodes.
std::vector<std::pair<int32_t, std::string>> identifiers(const source_file* f) {
  std::vector<std::pair<uint32_t, std::pair<int32_t, std::string>>> all;
  for (const source_node* n : nodes(f))
    if (n->VpiSourceKind() == vpiSrcName ||
        n->VpiSourceKind() == vpiSrcReference)
      all.push_back(
          {n->VpiStartOffset(), {n->VpiSourceKind(), std::string(textOf(n))}});
  std::sort(all.begin(), all.end());
  std::vector<std::pair<int32_t, std::string>> out;
  out.reserve(all.size());
  for (auto& [at, id] : all) out.push_back(std::move(id));
  return out;
}

constexpr int32_t N = vpiSrcName;
constexpr int32_t R = vpiSrcReference;

TEST(SourceViewNodes, SvReferences) {
  // Every identifier is a node: a declared one a name, any other a
  // reference -- keywords, numbers and comments are not.
  Compiled c({{"r.sv",
               "module m #(parameter P = 2) (input logic [P-1:0] a,\n"
               "  output logic [P-1:0] y); // a y P\n"
               "  logic [P-1:0] t;\n"
               "  assign t = a & ~y;\n"
               "  always_comb y = t[0] ? a : t;\n"
               "endmodule\n"}},
             {});
  checkInvariants(c);
  using V = std::vector<std::pair<int32_t, std::string>>;
  EXPECT_EQ(identifiers(c.file("r.sv")), (V{{N, "m"},
                                            {N, "P"},
                                            {R, "P"},
                                            {N, "a"},
                                            {R, "P"},
                                            {N, "y"},
                                            {R, "P"},
                                            {N, "t"},
                                            {R, "t"},
                                            {R, "a"},
                                            {R, "y"},
                                            {R, "y"},
                                            {R, "t"},
                                            {R, "a"},
                                            {R, "t"}}));
  checkRoundTrip(c);
}

TEST(SourceViewNodes, VhdlReferences) {
  Compiled c({{"r.vhd",
               "entity E is port (A : in bit; Y : out bit); end;\n"
               "architecture Rtl of E is\n"
               "  signal T : bit; -- A T\n"
               "begin\n"
               "  T <= not A;\n"
               "  Y <= T;\n"
               "end architecture Rtl;\n"}},
             {});
  checkInvariants(c);
  using V = std::vector<std::pair<int32_t, std::string>>;
  EXPECT_EQ(identifiers(c.file("r.vhd")), (V{{N, "E"},
                                             {N, "A"},
                                             {R, "bit"},
                                             {N, "Y"},
                                             {R, "bit"},
                                             {N, "Rtl"},
                                             {R, "E"},
                                             {N, "T"},
                                             {R, "bit"},
                                             {R, "T"},
                                             {R, "A"},
                                             {R, "Y"},
                                             {R, "T"},
                                             {R, "Rtl"}}));
  checkRoundTrip(c);
}

TEST(SourceViewNodes, SvReferencesInMacroArePlaced) {
  // An identifier a macro call writes is in no node: only the text the
  // file holds is named.
  Compiled c({{"m.sv",
               "`define SIG(n) sig_``n\n"
               "module m (input logic sig_a, output logic y);\n"
               "  assign y = `SIG(a);\n"
               "endmodule\n"}},
             {});
  checkInvariants(c);
  using V = std::vector<std::pair<int32_t, std::string>>;
  EXPECT_EQ(identifiers(c.file("m.sv")),
            (V{{N, "m"}, {N, "sig_a"}, {N, "y"}, {R, "y"}}));
  checkRoundTrip(c);
}

}  // namespace
}  // namespace SURELOG::srcview
