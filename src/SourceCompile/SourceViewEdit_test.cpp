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

// Edit simulation, one object kind at a time: the links of the restored
// view give every span that names the object, a rename is spliced there,
// the edited text is compiled again, and the new design is the old one with
// that one name changed -- nothing else.

#include <gtest/gtest.h>

#include <algorithm>
#include <cctype>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "SourceViewTestUtil.h"

namespace SURELOG::srcview {
namespace {

using UHDM::source_link;
using UHDM::source_node;
using T = UHDM::UHDM_OBJECT_TYPE;

std::string lower(std::string_view s) {
  std::string out(s);
  std::transform(out.begin(), out.end(), out.begin(),
                 [](unsigned char ch) { return std::tolower(ch); });
  return out;
}

// The offsets of every whole-word spelling of `word` in `text`, outside
// comments (any case for VHDL).
std::vector<uint32_t> codeWordOffsets(std::string_view text,
                                      std::string_view word, bool vhdl) {
  const std::string t = vhdl ? lower(text) : std::string(text);
  const std::string w = vhdl ? lower(word) : std::string(word);
  auto isId = [](char ch) {
    return std::isalnum(static_cast<unsigned char>(ch)) || ch == '_' ||
           ch == '$';
  };
  std::vector<uint32_t> out;
  for (size_t p = t.find(w); p != std::string::npos; p = t.find(w, p + 1)) {
    if ((p > 0 && isId(t[p - 1])) ||
        (p + w.size() < t.size() && isId(t[p + w.size()])))
      continue;
    const size_t line = t.rfind('\n', p) + 1;
    if (t.substr(line, p - line).find(vhdl ? "--" : "//") != std::string::npos)
      continue;
    out.push_back(static_cast<uint32_t>(p));
  }
  return out;
}

struct Rename {
  std::string file;  // the source the design is written in
  std::string text;
  std::vector<std::string> args;
  std::initializer_list<T> types;  // the kinds of the renamed object
  std::string from;                // its name in UHDM
  std::string to;
  bool vhdl = false;
};

// Renames the object through its links, and checks the edit, the new view
// and the new design.
void checkRename(const Rename& r) {
  Compiled c({{r.file, r.text}}, r.args);
  ASSERT_TRUE(c.ok());
  checkInvariants(c);
  const auto decls = objectsNamed(c, r.types, r.from);
  ASSERT_FALSE(decls.empty()) << r.from;
  const auto nodes = renameNodes(c, decls);
  // The spans are every spelling of the name in the code, and only those.
  std::vector<uint32_t> starts;
  starts.reserve(nodes.size());
  for (const source_node* n : nodes) starts.push_back(n->VpiStartOffset());
  std::sort(starts.begin(), starts.end());
  EXPECT_EQ(starts, codeWordOffsets(r.text, r.from, r.vhdl));
  const auto edits = splicesFor(c, nodes, r.to);
  auto after = recompile(c, applySplices(c, edits));
  ASSERT_TRUE(after->ok());
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  // The renamed object exists, the old name is gone, and the design is the
  // old one with the name changed.
  const std::string to = r.vhdl ? lower(r.to) : r.to;
  EXPECT_FALSE(objectsNamed(*after, r.types, to).empty()) << to;
  EXPECT_TRUE(objectsNamed(*after, r.types, r.from).empty()) << r.from;
  EXPECT_TRUE(
      sameDesign(after->designDump(), replaceWord(c.designDump(), r.from, to)));
}

const char* const kSv =
    "package cfg_pkg;\n"
    "  typedef enum logic [1:0] {ST_IDLE, ST_RUN, ST_DONE} state_t;\n"
    "  localparam int DEPTH = 4;\n"
    "  function automatic logic [3:0] bump(input logic [3:0] v);\n"
    "    return v + 4'd1;\n"
    "  endfunction\n"
    "endpackage\n"
    "module unit #(parameter int WIDTH = 4)\n"
    "  (input logic clk, input logic [WIDTH-1:0] d,\n"
    "   output logic [WIDTH-1:0] q);\n"
    "  import cfg_pkg::*;\n"
    "  typedef logic [WIDTH-1:0] word_t;\n"
    "  word_t hold_r;\n"
    "  cfg_pkg::state_t state;\n"
    "  task automatic clear_all();\n"
    "    hold_r = '0;\n"
    "  endtask\n"
    "  always_ff @(posedge clk) begin\n"
    "    if (state == ST_IDLE) hold_r <= bump(d);\n"
    "    else hold_r <= d;\n"
    "    state <= (state == ST_IDLE) ? ST_RUN : ST_IDLE;\n"
    "  end\n"
    "  for (genvar gi = 0; gi < DEPTH; gi++) begin : g_lane\n"
    "    logic lane_bit;\n"
    "    assign lane_bit = hold_r[gi];\n"
    "  end\n"
    "  assign q = hold_r; // a comment naming hold_r and WIDTH\n"
    "endmodule\n"
    "module top (input logic clk, input logic [7:0] d, output logic [7:0] "
    "q);\n"
    "  unit #(.WIDTH(8)) u_unit (.clk(clk), .d(d), .q(q));\n"
    "endmodule\n";

Rename sv(std::initializer_list<T> types, std::string from, std::string to) {
  Rename r{"d.sv", kSv, {"-elabuhdm", "-top", "top"}, types};
  r.from = std::move(from);
  r.to = std::move(to);
  return r;
}

TEST(SourceViewEdit, SvVariable) {
  checkRename(sv({T::uhdmlogic_var, T::uhdmlogic_net, T::uhdmstruct_var},
                 "hold_r", "keep_q"));
}

TEST(SourceViewEdit, SvParameter) {
  checkRename(sv({T::uhdmparameter}, "WIDTH", "NBITS"));
}

TEST(SourceViewEdit, SvPackageParameter) {
  checkRename(sv({T::uhdmparameter}, "DEPTH", "LANES"));
}

TEST(SourceViewEdit, SvEnumVariable) {
  checkRename(sv({T::uhdmenum_var, T::uhdmlogic_var}, "state", "phase"));
}

TEST(SourceViewEdit, SvEnumLiteral) {
  checkRename(sv({T::uhdmenum_const}, "ST_RUN", "ST_BUSY"));
}

TEST(SourceViewEdit, SvTypedef) {
  checkRename(sv({T::uhdmlogic_typespec}, "word_t", "data_t"));
}

TEST(SourceViewEdit, SvEnumTypedef) {
  checkRename(sv({T::uhdmenum_typespec}, "state_t", "fsm_t"));
}

TEST(SourceViewEdit, SvFunction) {
  checkRename(sv({T::uhdmfunction}, "bump", "incr"));
}

TEST(SourceViewEdit, SvTask) {
  checkRename(sv({T::uhdmtask}, "clear_all", "reset_all"));
}

TEST(SourceViewEdit, SvGenerateScope) {
  // Each elaborated scope `g_lane[i]` is linked to the generate construct;
  // its label is the name node there.
  Compiled c({{"d.sv", kSv}}, {"-elabuhdm", "-top", "top"});
  checkInvariants(c);
  std::set<const source_node*> labels;
  std::set<std::string_view> scopes;
  for (const source_link* l : c.links()) {
    const std::string_view name = l->Linked_object()->VpiName();
    if (l->Linked_object()->UhdmType() != T::uhdmgen_scope_array ||
        name.rfind("g_lane[", 0) != 0)
      continue;
    scopes.insert(name);
    EXPECT_EQ(l->Source_node()->VpiSourceKind(), vpiSrcSvGenerate);
    const source_node* label = identifierOf(l->Source_node(), "g_lane");
    ASSERT_NE(label, nullptr);
    labels.insert(label);
  }
  EXPECT_EQ(scopes, (std::set<std::string_view>{"g_lane[0]", "g_lane[1]",
                                                "g_lane[2]", "g_lane[3]"}));
  ASSERT_EQ(labels.size(), 1u);
  std::vector<uint32_t> starts{(*labels.begin())->VpiStartOffset()};
  EXPECT_EQ(starts, codeWordOffsets(kSv, "g_lane", false));
  const std::vector<Splice> edits{spliceAt(c, *labels.begin(), "g_slice")};
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_TRUE(sameDesign(after->designDump(),
                         replaceWord(c.designDump(), "g_lane", "g_slice")));
}

TEST(SourceViewEdit, SvInstance) {
  checkRename(sv({T::uhdmmodule_inst, T::uhdmref_module}, "u_unit", "u_core"));
}

TEST(SourceViewEdit, SvPackage) {
  checkRename(sv({T::uhdmpackage}, "cfg_pkg", "conf_pkg"));
}

const char* const kVhdl =
    "package Cfg_Pkg is\n"
    "  constant Lanes : natural := 2;\n"
    "  type Mode_T is (Mode_Off, Mode_On);\n"
    "  function Flip (V : bit) return bit;\n"
    "end package;\n"
    "package body Cfg_Pkg is\n"
    "  function Flip (V : bit) return bit is begin return not V; end;\n"
    "end package body;\n"
    "use work.Cfg_Pkg.all;\n"
    "entity Unit_E is\n"
    "  generic (Width : natural := 4);\n"
    "  port (Clk : in bit; D : in bit_vector(Width - 1 downto 0);\n"
    "        Q : out bit_vector(Width - 1 downto 0));\n"
    "end entity;\n"
    "architecture Rtl of Unit_E is\n"
    "  signal Hold_R : bit_vector(Width - 1 downto 0);\n"
    "  signal Mode : Mode_T;\n"
    "begin\n"
    "  P_Seq : process (Clk) begin\n"
    "    if Clk'event and Clk = '1' then\n"
    "      Hold_R <= D;\n"
    "      if Mode = Mode_Off then Mode <= Mode_On; end if;\n"
    "    end if;\n"
    "  end process;\n"
    "  Q(0) <= Flip(Hold_R(0)); -- Hold_R in a comment\n"
    "  Q(Width - 1 downto 1) <= Hold_R(Width - 1 downto 1);\n"
    "end architecture;\n"
    "entity Top is port (Clk : in bit; D : in bit_vector(7 downto 0);\n"
    "  Q : out bit_vector(7 downto 0)); end;\n"
    "architecture S of Top is begin\n"
    "  U_Unit : entity work.Unit_E generic map (Width => 8)\n"
    "    port map (Clk => Clk, D => D, Q => Q);\n"
    "end;\n";

Rename vhdl(std::initializer_list<T> types, std::string from, std::string to) {
  Rename r{"d.vhd", kVhdl, {"-elabuhdm", "-top", "Top"}, types};
  r.from = std::move(from);
  r.to = std::move(to);
  r.vhdl = true;
  return r;
}

TEST(SourceViewEdit, VhdlSignal) {
  checkRename(vhdl({T::uhdmlogic_net, T::uhdmarray_net}, "hold_r", "Keep_Q"));
}

TEST(SourceViewEdit, VhdlGeneric) {
  checkRename(vhdl({T::uhdmparameter}, "width", "NBits"));
}

TEST(SourceViewEdit, VhdlPackageConstant) {
  checkRename(vhdl({T::uhdmparameter}, "lanes", "Slices"));
}

TEST(SourceViewEdit, VhdlEnumLiteral) {
  checkRename(vhdl({T::uhdmenum_const}, "mode_on", "Mode_Run"));
}

TEST(SourceViewEdit, VhdlType) {
  checkRename(vhdl({T::uhdmenum_typespec}, "mode_t", "State_T"));
}

TEST(SourceViewEdit, VhdlFunction) {
  checkRename(vhdl({T::uhdmfunction}, "flip", "Invert"));
}

TEST(SourceViewEdit, VhdlProcess) {
  // The process is linked to its construct, whose label is a name node.
  // UHDM keeps no process label, so the design does not change at all;
  // the view does.
  Compiled c({{"d.vhd", kVhdl}}, {"-elabuhdm", "-top", "Top"});
  checkInvariants(c);
  std::set<const source_node*> labels;
  for (const source_link* l : c.links())
    if (l->Linked_object()->UhdmType() == T::uhdmalways &&
        l->Source_node()->VpiSourceKind() == vpiSrcVhdlProcess &&
        l->Source_node()->VpiName() == "P_Seq")
      labels.insert(identifierOf(l->Source_node(), "P_Seq"));
  ASSERT_EQ(labels.size(), 1u);
  ASSERT_NE(*labels.begin(), nullptr);
  const std::vector<Splice> edits{spliceAt(c, *labels.begin(), "P_Reg")};
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_TRUE(sameDesign(after->designDump(), c.designDump()));
  size_t renamed = 0;
  for (const source_link* l : after->links())
    if (l->Linked_object()->UhdmType() == T::uhdmalways &&
        l->Source_node()->VpiName() == "P_Reg")
      ++renamed;
  EXPECT_EQ(renamed, 2u);  // the definition's and the instance's
}

// A generic in the bounds of a slice: VHDL folds the bounds into a value,
// which is linked to the references it was folded from (#4603).
TEST(SourceViewEdit, VhdlGenericInSliceBounds) {
  Rename r{"s.vhd",
           "entity S is generic (Width : natural := 4);\n"
           "  port (D : in bit_vector(3 downto 0);\n"
           "        Q : out bit_vector(3 downto 0)); end;\n"
           "architecture A of S is begin\n"
           "  Q(Width - 1 downto 1) <= D(Width - 1 downto 1);\n"
           "  Q(0) <= D(0);\n"
           "end;\n",
           {"-elabuhdm", "-top", "S"},
           {T::uhdmparameter},
           "width",
           "Size"};
  r.vhdl = true;
  checkRename(r);
}

TEST(SourceViewEdit, VhdlInstance) {
  checkRename(vhdl({T::uhdmmodule_inst}, "u_unit", "U_Core"));
}

}  // namespace
}  // namespace SURELOG::srcview
