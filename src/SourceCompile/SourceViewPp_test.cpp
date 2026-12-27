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

// Source view, preprocessing: conditional regions follow what the command
// line selects, macro definitions and calls and includes are where they are
// written; VHDL conditional analysis, translate_off, libraries,
// configurations and case.

#include <gtest/gtest.h>

#include <algorithm>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "SourceViewTestUtil.h"

namespace SURELOG::srcview {
namespace {

using UHDM::source_file;
using UHDM::source_link;
using UHDM::source_node;
using UHDM::source_occurrence;
using UHDM::source_region;
using T = UHDM::UHDM_OBJECT_TYPE;

// The texts of the regions of `kind` in `f`, in file order.
std::vector<std::string> regionTexts(const source_file* f, int32_t kind) {
  std::vector<std::pair<uint32_t, std::string>> v;
  for (const source_region* r : findRegions(f, kind))
    v.emplace_back(r->VpiStartOffset(), std::string(textOf(f, r)));
  std::sort(v.begin(), v.end());
  std::vector<std::string> out;
  out.reserve(v.size());
  for (auto& [s, t] : v) out.push_back(std::move(t));
  return out;
}

// The conditional directives of group `group`, in order, as
// "keyword:predicate:selected".
std::vector<std::string> armsOf(const source_file* f, uint32_t group) {
  std::vector<std::pair<uint32_t, std::string>> arms;
  for (const source_region* r : findRegions(f, vpiSrcCondDirective))
    if (r->VpiRegionGroup() == group)
      arms.emplace_back(r->VpiStartOffset(),
                        StrCat(r->VpiName(), ":", r->VpiPredicate(), ":",
                               r->VpiSelected() ? 1 : 0));
  std::sort(arms.begin(), arms.end());
  std::vector<std::string> out;
  out.reserve(arms.size());
  for (auto& [s, a] : arms) out.push_back(std::move(a));
  return out;
}

// The group of the directive starting at `offset`.
uint32_t groupAt(const source_file* f, size_t offset) {
  for (const source_region* r : findRegions(f, vpiSrcCondDirective))
    if (r->VpiStartOffset() == offset) return r->VpiRegionGroup();
  ADD_FAILURE() << "no directive at " << offset;
  return 0;
}

// Whether the design has a link to an object named `name`.
bool declared(const Compiled& c, std::string_view name) {
  const auto links = c.links();
  return std::any_of(links.begin(), links.end(), [&](const source_link* l) {
    return l->Linked_object()->VpiName() == name;
  });
}

const char* const kIfdef =
    "module top;\n"
    "`ifdef FAST\n"
    "  logic fast_sel;\n"
    "`elsif SLOW\n"
    "  logic slow_sel;\n"
    "`ifndef NESTED\n"
    "  logic not_nested;\n"
    "`else\n"
    "  logic nested;\n"
    "`endif\n"
    "`else\n"
    "  logic default_sel;\n"
    "`endif\n"
    "endmodule\n";

TEST(SourceViewPp, IfdefNestNothingDefined) {
  const std::string sv = kIfdef;
  Compiled c({{"t.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("t.sv");
  ASSERT_NE(f, nullptr);
  const uint32_t outer = groupAt(f, sv.find("`ifdef"));
  const uint32_t inner = groupAt(f, sv.find("`ifndef"));
  EXPECT_NE(outer, inner);
  EXPECT_EQ(armsOf(f, outer),
            (std::vector<std::string>{"ifdef:FAST:0", "elsif:SLOW:0", "else::1",
                                      "endif::1"}));
  // The nested group is not read at all: none of its arms is taken.
  EXPECT_EQ(armsOf(f, inner), (std::vector<std::string>{
                                  "ifndef:NESTED:0", "else::0", "endif::1"}));
  EXPECT_TRUE(declared(c, "default_sel"));
  EXPECT_FALSE(declared(c, "fast_sel"));
  EXPECT_FALSE(declared(c, "slow_sel"));
  // The inactive text: each unselected arm's body, whole.
  const auto inactive = regionTexts(f, vpiSrcInactive);
  EXPECT_NE(
      std::find(inactive.begin(), inactive.end(), "\n  logic fast_sel;\n"),
      inactive.end());
  bool slow = false;
  for (const std::string& t : inactive)
    if (t.find("slow_sel") != std::string::npos &&
        t.find("`endif") != std::string::npos)
      slow = true;
  EXPECT_TRUE(slow);
  for (const std::string& t : inactive)
    EXPECT_EQ(t.find("default_sel"), std::string::npos);
}

TEST(SourceViewPp, IfdefNestDefineSlow) {
  const std::string sv = kIfdef;
  Compiled c({{"t.sv", sv}}, {"-elabuhdm", "-DSLOW"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("t.sv");
  ASSERT_NE(f, nullptr);
  const uint32_t outer = groupAt(f, sv.find("`ifdef"));
  const uint32_t inner = groupAt(f, sv.find("`ifndef"));
  EXPECT_EQ(armsOf(f, outer),
            (std::vector<std::string>{"ifdef:FAST:0", "elsif:SLOW:1", "else::0",
                                      "endif::1"}));
  EXPECT_EQ(armsOf(f, inner), (std::vector<std::string>{
                                  "ifndef:NESTED:1", "else::0", "endif::1"}));
  EXPECT_TRUE(declared(c, "slow_sel"));
  EXPECT_TRUE(declared(c, "not_nested"));
  EXPECT_FALSE(declared(c, "nested"));
  EXPECT_FALSE(declared(c, "default_sel"));
  EXPECT_EQ(
      regionTexts(f, vpiSrcInactive),
      (std::vector<std::string>{"\n  logic fast_sel;\n", "\n  logic nested;\n",
                                "\n  logic default_sel;\n"}));
  // The selected declarations are records where they are written.
  const source_node* n = findNode(f, vpiSrcSvVarDecl, "not_nested");
  ASSERT_NE(n, nullptr);
  EXPECT_EQ(n->VpiStartOffset(), sv.find("logic not_nested;"));
  // The define is a build setting.
  bool setting = false;
  for (const UHDM::build_setting* b : *c.view()->Build_settings())
    if (b->VpiSourceKind() == vpiSrcSettingDefine && b->VpiName() == "SLOW")
      setting = true;
  EXPECT_TRUE(setting);
}

TEST(SourceViewPp, IfdefNestDefineSlowAndNested) {
  const std::string sv = kIfdef;
  Compiled c({{"t.sv", sv}}, {"-elabuhdm", "-DSLOW", "-DNESTED=1"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("t.sv");
  ASSERT_NE(f, nullptr);
  const uint32_t inner = groupAt(f, sv.find("`ifndef"));
  EXPECT_EQ(armsOf(f, inner), (std::vector<std::string>{
                                  "ifndef:NESTED:0", "else::1", "endif::1"}));
  EXPECT_TRUE(declared(c, "nested"));
  EXPECT_FALSE(declared(c, "not_nested"));
  EXPECT_EQ(regionTexts(f, vpiSrcInactive),
            (std::vector<std::string>{"\n  logic fast_sel;\n",
                                      "\n  logic not_nested;\n",
                                      "\n  logic default_sel;\n"}));
}

TEST(SourceViewPp, IfdefDefineFast) {
  const std::string sv = kIfdef;
  Compiled c({{"t.sv", sv}}, {"-elabuhdm", "+define+FAST"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("t.sv");
  ASSERT_NE(f, nullptr);
  const uint32_t outer = groupAt(f, sv.find("`ifdef"));
  EXPECT_EQ(armsOf(f, outer),
            (std::vector<std::string>{"ifdef:FAST:1", "elsif:SLOW:0", "else::0",
                                      "endif::1"}));
  EXPECT_TRUE(declared(c, "fast_sel"));
  EXPECT_FALSE(declared(c, "slow_sel"));
  EXPECT_FALSE(declared(c, "default_sel"));
}

TEST(SourceViewPp, MacroDefinitionsAndCalls) {
  const std::string sv =
      "`define W 3\n"
      "`define INNER(a, b) ((a) + (b))\n"
      "`define OUTER(x) `INNER(x, 1)\n"
      "`define DECLS(n) \\\n"
      "  logic [n-1:0] v_``n; \\\n"
      "  logic [n-1:0] u_``n;\n"
      "module top;\n"
      "  localparam int P = `OUTER(2);\n"
      "  localparam int Q = `INNER(`W, 2), R = `W;\n"
      "  `DECLS(4)\n"
      "  logic after;\n"
      "endmodule\n";
  Compiled c({{"m.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("m.sv");
  ASSERT_NE(f, nullptr);
  // Definitions: from `define to the end of the line, continuation lines
  // included.
  const source_region* w = findRegion(f, vpiSrcMacroDefinition, "W");
  ASSERT_NE(w, nullptr);
  EXPECT_EQ(textOf(f, w), "`define W 3\n");
  EXPECT_EQ(w->VpiStartOffset(), 0u);
  const source_region* inner = findRegion(f, vpiSrcMacroDefinition, "INNER");
  ASSERT_NE(inner, nullptr);
  EXPECT_EQ(textOf(f, inner), "`define INNER(a, b) ((a) + (b))\n");
  const source_region* decls = findRegion(f, vpiSrcMacroDefinition, "DECLS");
  ASSERT_NE(decls, nullptr);
  EXPECT_EQ(decls->VpiStartOffset(), sv.find("`define DECLS"));
  EXPECT_EQ(decls->VpiEndOffset(), sv.find("module top;"));
  // Calls: their text, their definition.
  auto one = [&](std::string_view name,
                 std::string_view text) -> const source_occurrence* {
    std::vector<const source_occurrence*> matching;
    for (const source_occurrence* o :
         findOccurrences(f, vpiSrcMacroExpansion, name))
      if (textOf(f, o) == text) matching.push_back(o);
    EXPECT_EQ(matching.size(), 1u) << name;
    return matching.empty() ? nullptr : matching.front();
  };
  const source_occurrence* outer = one("OUTER", "`OUTER(2)");
  ASSERT_NE(outer, nullptr);
  EXPECT_EQ(outer->VpiStartOffset(), sv.find("`OUTER(2)"));
  ASSERT_NE(outer->Definition(), nullptr);
  EXPECT_EQ(outer->Definition()->VpiStartOffset(), sv.find("`define OUTER"));
  // A macro with a macro in its arguments: the inner call is nested in it.
  const source_occurrence* withArg = one("INNER", "`INNER(`W, 2)");
  ASSERT_NE(withArg, nullptr);
  EXPECT_EQ(withArg->Definition(), inner);
  std::vector<const source_occurrence*> ws =
      findOccurrences(f, vpiSrcMacroExpansion, "W");
  std::sort(ws.begin(), ws.end(), [](auto* a, auto* b) {
    return a->VpiStartOffset() < b->VpiStartOffset();
  });
  ASSERT_EQ(ws.size(), 2u);
  EXPECT_EQ(ws[0]->VpiStartOffset(), sv.find("`W, 2"));
  EXPECT_EQ(textOf(f, ws[0]), "`W");
  EXPECT_EQ(ws[0]->Parent_occurrence(), withArg);
  EXPECT_EQ(ws[0]->Definition(), w);
  EXPECT_EQ(ws[1]->VpiStartOffset(), sv.find("`W;"));
  EXPECT_EQ(ws[1]->Parent_occurrence(), nullptr);
  // A multi-line macro call.
  const source_occurrence* d = one("DECLS", "`DECLS(4)");
  ASSERT_NE(d, nullptr);
  EXPECT_EQ(d->Definition(), decls);
  // The records after the calls are on their bytes.
  const source_node* q = findNode(f, vpiSrcSvParamDecl, "Q");
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(textOf(q), "localparam int Q = `INNER(`W, 2), R = `W;");
  ASSERT_EQ(nameNodes(q).size(), 2u);
  EXPECT_EQ(nameNodes(q)[1]->VpiStartOffset(), sv.find("R = `W"));
  const source_node* after = findNode(f, vpiSrcSvVarDecl, "after");
  ASSERT_NE(after, nullptr);
  EXPECT_EQ(after->VpiStartOffset(), sv.find("logic after;"));
}

TEST(SourceViewPp, MacroDefinedInIfdef) {
  // Which definition of a macro is used is the selected arm's.
  const std::string sv =
      "`ifdef WIDE\n"
      "`define W 8\n"
      "`else\n"
      "`define W 4\n"
      "`endif\n"
      "module top; logic [`W-1:0] v; endmodule\n";
  for (const bool wide : {false, true}) {
    SCOPED_TRACE(wide);
    Compiled c({{"m.sv", sv}},
               wide ? std::vector<std::string>{"-elabuhdm", "-DWIDE"}
                    : std::vector<std::string>{"-elabuhdm"});
    checkInvariants(c);
    checkRoundTrip(c);
    const source_file* f = c.file("m.sv");
    ASSERT_NE(f, nullptr);
    const auto occ = findOccurrences(f, vpiSrcMacroExpansion, "W");
    ASSERT_EQ(occ.size(), 1u);
    ASSERT_NE(occ[0]->Definition(), nullptr);
    EXPECT_EQ(textOf(f, occ[0]->Definition()),
              wide ? "`define W 8\n" : "`define W 4\n");
    // Both definitions are recorded; only one is selected.
    std::set<std::string> selected, all;
    for (const source_region* r : findRegions(f, vpiSrcMacroDefinition)) {
      all.emplace(textOf(f, r));
      if (r->VpiSelected()) selected.emplace(textOf(f, r));
    }
    EXPECT_EQ(all.size(), 2u);
    EXPECT_EQ(selected, (std::set<std::string>{wide ? "`define W 8\n"
                                                    : "`define W 4\n"}));
  }
}

TEST(SourceViewPp, IncludeOccurrences) {
  const std::string a = "`include \"b.svh\"\nlocalparam int A = B;\n";
  const std::string b = "localparam int B = 1;\n";
  const std::string top =
      "module top;\n"
      "`include \"a.svh\"\n"
      "endmodule\n"
      "module other;\n"
      "`include \"b.svh\"\n"
      "endmodule\n";
  Compiled c(
      {{"inc/a.svh", a, false}, {"inc/b.svh", b, false}, {"top.sv", top}},
      {"-elabuhdm", "+incdir+@DIR@/inc"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* ft = c.file("top.sv");
  const source_file* fa = c.file("a.svh");
  const source_file* fb = c.file("b.svh");
  ASSERT_NE(ft, nullptr);
  ASSERT_NE(fa, nullptr);
  ASSERT_NE(fb, nullptr);
  // In top.sv: two includes, at their directives.
  const auto inTop = findOccurrences(ft, vpiSrcInclude, "a.svh");
  ASSERT_EQ(inTop.size(), 1u);
  EXPECT_EQ(textOf(ft, inTop[0]), "`include \"a.svh\"");
  EXPECT_EQ(inTop[0]->Target_file(), fa);
  EXPECT_EQ(inTop[0]->Parent_occurrence(), nullptr);
  const auto bInTop = findOccurrences(ft, vpiSrcInclude, "b.svh");
  ASSERT_EQ(bInTop.size(), 1u);
  EXPECT_EQ(bInTop[0]->VpiStartOffset(), top.find("`include \"b.svh\""));
  EXPECT_EQ(bInTop[0]->Target_file(), fb);
  // In a.svh: the nested include, under top.sv's include of a.svh.
  const auto inA = findOccurrences(fa, vpiSrcInclude, "b.svh");
  ASSERT_EQ(inA.size(), 1u);
  EXPECT_EQ(inA[0]->VpiStartOffset(), 0u);
  EXPECT_EQ(inA[0]->Target_file(), fb);
  EXPECT_EQ(inA[0]->Parent_occurrence(), inTop[0]);
  // b.svh is one file, read twice: its parameter is one record.
  EXPECT_EQ(findNodes(fb, vpiSrcSvParamDecl, "B").size(), 1u);
  EXPECT_EQ(fa->VpiLanguage(), kLangSv);
  EXPECT_EQ(fb->VpiLanguage(), kLangSv);
}

// An indented `include does not shift the columns of the included file's
// first line (#4602): the parameter B read through `module other` is
// located where it is written.
TEST(SourceViewPp, IndentedInclude) {
  const std::string b = "localparam int B = 1;\n";
  const std::string top =
      "module top;\n"
      "`include \"b.svh\"\n"
      "endmodule\n"
      "module other;\n"
      "  `include \"b.svh\"\n"
      "endmodule\n";
  Compiled c({{"b.svh", b, false}, {"top.sv", top}},
             {"-elabuhdm", "+incdir+@DIR@"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* fb = c.file("b.svh");
  ASSERT_NE(fb, nullptr);
  const auto params = findNodes(fb, vpiSrcSvParamDecl, "B");
  ASSERT_EQ(params.size(), 1u);
  EXPECT_EQ(textOf(params[0]), "localparam int B = 1;");
  for (const source_link* l : linksTo(c, T::uhdmparameter, "B"))
    EXPECT_EQ(textOf(l->Source_node()), "B") << l->VpiInstancePath();
}

TEST(SourceViewPp, SvTranslateOffFiltered) {
  const std::string sv =
      "module top;\n"
      "  logic kept_a;\n"
      "  // synopsys translate_off\n"
      "  logic sim_only;\n"
      "  initial $display(\"sim\");\n"
      "  // synopsys translate_on\n"
      "  logic kept_b;\n"
      "  // pragma translate_off\n"
      "  logic sim_two;\n"
      "  // pragma translate_on\n"
      "endmodule\n";
  Compiled c({{"t.sv", sv}}, {"-elabuhdm", "-filterprotected"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("t.sv");
  ASSERT_NE(f, nullptr);
  EXPECT_EQ(
      regionTexts(f, vpiSrcFiltered),
      (std::vector<std::string>{"logic sim_only;\n  initial $display(\"sim\");",
                                "logic sim_two;"}));
  for (const source_region* r : findRegions(f, vpiSrcFiltered)) {
    EXPECT_EQ(r->VpiName(), "translate_off");
    EXPECT_FALSE(r->VpiSelected());
  }
  EXPECT_FALSE(declared(c, "sim_only"));
  EXPECT_FALSE(declared(c, "sim_two"));
  EXPECT_TRUE(declared(c, "kept_a"));
  EXPECT_TRUE(declared(c, "kept_b"));
  EXPECT_EQ(findNode(f, vpiSrcSvVarDecl, "sim_only"), nullptr);
}

TEST(SourceViewPp, SvTranslateOffNotFiltered) {
  // Without the option the pragma is a comment: nothing is filtered.
  const std::string sv =
      "module top;\n"
      "  // synopsys translate_off\n"
      "  logic sim_only;\n"
      "  // synopsys translate_on\n"
      "endmodule\n";
  Compiled c({{"t.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("t.sv");
  ASSERT_NE(f, nullptr);
  EXPECT_TRUE(findRegions(f, vpiSrcFiltered).empty());
  EXPECT_TRUE(declared(c, "sim_only"));
  EXPECT_NE(findNode(f, vpiSrcSvVarDecl, "sim_only"), nullptr);
}

// A translate_off region inside an `ifndef that is not taken keeps the lines
// that follow it where they are (Surelog#4855: the translate_on line was
// counted twice, and every later line moved down by one).
TEST(SourceViewPp, SvTranslateOffInUntakenIfdefKeepsLines) {
  const std::string sv =
      "module top;\n"
      "`ifndef SYNTHESIS\n"
      "  // synopsys translate_off\n"
      "  logic sim_only;\n"
      "  // synopsys translate_on\n"
      "`endif\n"
      "  logic kept;\n"
      "endmodule\n";
  Compiled c({{"t.sv", sv}}, {"-elabuhdm", "-filterprotected", "-DSYNTHESIS"});
  ASSERT_TRUE(c.ok());
  checkInvariants(c);
  std::vector<int32_t> lines;
  for (const source_link* l : c.links())
    if (l->Linked_object()->VpiName() == "kept")
      lines.push_back(l->Linked_object()->VpiLineNo());
  ASSERT_FALSE(lines.empty());
  for (int32_t line : lines) EXPECT_EQ(line, 7);
  EXPECT_FALSE(declared(c, "sim_only"));
}

const char* const kVhdlCond =
    "entity E is port (A : in bit; Y : out bit); end;\n"
    "architecture R of E is\n"
    "begin\n"
    "`if MODE = \"fast\" then\n"
    "  Y <= A;\n"
    "`elsif MODE = \"slow\" then\n"
    "  Y <= not A;\n"
    "`else\n"
    "  Y <= '0';\n"
    "`end if\n"
    "end;\n";

TEST(SourceViewPp, VhdlConditionalAnalysisFast) {
  const std::string vhdl = kVhdlCond;
  Compiled c({{"e.vhd", vhdl}}, {"-elabuhdm", "-vhdlcond", "MODE=fast"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("e.vhd");
  ASSERT_NE(f, nullptr);
  const uint32_t g = groupAt(f, vhdl.find("`if"));
  EXPECT_EQ(armsOf(f, g), (std::vector<std::string>{"if:MODE = \"fast\":1",
                                                    "elsif:MODE = \"slow\":0",
                                                    "else::0", "end::1"}));
  const auto assigns = assignsTo(f, vpiSrcVhdlConcurrentAssign, "Y");
  ASSERT_EQ(assigns.size(), 1u);
  EXPECT_EQ(textOf(assigns[0]), "Y <= A;");
  bool setting = false;
  for (const UHDM::build_setting* b : *c.view()->Build_settings())
    if (b->VpiSourceKind() == vpiSrcSettingVhdlCond &&
        b->VpiSettingValue() == "fast")
      setting = true;
  EXPECT_TRUE(setting);
}

TEST(SourceViewPp, VhdlConditionalAnalysisSlow) {
  const std::string vhdl = kVhdlCond;
  Compiled c({{"e.vhd", vhdl}}, {"-elabuhdm", "-vhdlcond", "MODE=slow"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("e.vhd");
  ASSERT_NE(f, nullptr);
  const uint32_t g = groupAt(f, vhdl.find("`if"));
  EXPECT_EQ(armsOf(f, g), (std::vector<std::string>{"if:MODE = \"fast\":0",
                                                    "elsif:MODE = \"slow\":1",
                                                    "else::0", "end::1"}));
  const auto assigns = assignsTo(f, vpiSrcVhdlConcurrentAssign, "Y");
  ASSERT_EQ(assigns.size(), 1u);
  EXPECT_EQ(textOf(assigns[0]), "Y <= not A;");
  // The arms not analyzed are inactive.
  const auto inactive = regionTexts(f, vpiSrcInactive);
  ASSERT_EQ(inactive.size(), 2u);
  EXPECT_NE(inactive[0].find("Y <= A;"), std::string::npos);
  EXPECT_NE(inactive[1].find("Y <= '0';"), std::string::npos);
}

TEST(SourceViewPp, VhdlConditionalAnalysisElse) {
  const std::string vhdl = kVhdlCond;
  Compiled c({{"e.vhd", vhdl}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("e.vhd");
  ASSERT_NE(f, nullptr);
  const auto assigns = assignsTo(f, vpiSrcVhdlConcurrentAssign, "Y");
  ASSERT_EQ(assigns.size(), 1u);
  EXPECT_EQ(textOf(assigns[0]), "Y <= '0';");
}

const char* const kVhdlTranslate =
    "entity E is port (A : in bit; Y : out bit); end;\n"
    "architecture R of E is\n"
    "  signal Kept : bit;\n"
    "  -- pragma translate_off\n"
    "  signal Sim_Only : bit;\n"
    "  -- pragma translate_on\n"
    "begin\n"
    "  Kept <= A;\n"
    "  -- synthesis translate_off\n"
    "  Sim_Only <= A;\n"
    "  -- synthesis translate_on\n"
    "  Y <= Kept;\n"
    "end;\n";

TEST(SourceViewPp, VhdlTranslateOffFiltered) {
  const std::string vhdl = kVhdlTranslate;
  Compiled c({{"e.vhd", vhdl}}, {"-elabuhdm", "-filterprotected"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("e.vhd");
  ASSERT_NE(f, nullptr);
  EXPECT_EQ(
      regionTexts(f, vpiSrcFiltered),
      (std::vector<std::string>{"signal Sim_Only : bit;", "Sim_Only <= A;"}));
  EXPECT_FALSE(declared(c, "sim_only"));
  EXPECT_TRUE(declared(c, "kept"));
  EXPECT_EQ(findNode(f, vpiSrcVhdlSignalDecl, "Sim_Only"), nullptr);
}

TEST(SourceViewPp, VhdlTranslateOffNotFiltered) {
  const std::string vhdl = kVhdlTranslate;
  Compiled c({{"e.vhd", vhdl}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("e.vhd");
  ASSERT_NE(f, nullptr);
  EXPECT_TRUE(findRegions(f, vpiSrcFiltered).empty());
  EXPECT_TRUE(declared(c, "sim_only"));
  EXPECT_NE(findNode(f, vpiSrcVhdlSignalDecl, "Sim_Only"), nullptr);
}

TEST(SourceViewPp, VhdlLibraries) {
  // Two entities named the same in two libraries, from a library map.
  const std::string libA =
      "entity Cell is port (A : in bit; Y : out bit); end;\n"
      "architecture R of Cell is begin Y <= A; end;\n";
  const std::string libB =
      "entity Cell is port (A : in bit; Y : out bit); end;\n"
      "architecture R of Cell is begin Y <= not A; end;\n";
  const std::string top =
      "library lib_a, lib_b;\n"
      "entity Top is port (I : in bit; O1, O2 : out bit); end;\n"
      "architecture S of Top is begin\n"
      "  U_A : entity lib_a.Cell port map (A => I, Y => O1);\n"
      "  U_B : entity lib_b.Cell port map (A => I, Y => O2);\n"
      "end;\n";
  const std::string map =
      "library lib_a a/*.vhd;\n"
      "library lib_b b/*.vhd;\n";
  Compiled c({{"a/cell.vhd", libA},
              {"b/cell.vhd", libB},
              {"top.vhd", top},
              {"libs.map", map, false}},
             {"-elabuhdm", "-map", "@DIR@/libs.map", "-top", "Top"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* fa = c.file("a/cell.vhd");
  const source_file* fb = c.file("b/cell.vhd");
  const source_file* ft = c.file("top.vhd");
  ASSERT_NE(fa, nullptr);
  ASSERT_NE(fb, nullptr);
  ASSERT_NE(ft, nullptr);
  EXPECT_EQ(fa->VhpiLibLogicalNameP(), "lib_a");
  EXPECT_EQ(fb->VhpiLibLogicalNameP(), "lib_b");
  EXPECT_EQ(ft->VhpiLibLogicalNameP(), "work");
  // The library settings name each file.
  std::set<std::pair<std::string, std::string>> libs;
  for (const UHDM::build_setting* b : *c.view()->Build_settings())
    if (b->VpiSourceKind() == vpiSrcSettingLibrary && b->Source_file())
      libs.emplace(std::string(b->VpiSettingValue()),
                   std::string(b->Source_file()->VpiName()));
  EXPECT_TRUE(libs.count({"lib_a", std::string(fa->VpiName())}));
  EXPECT_TRUE(libs.count({"lib_b", std::string(fb->VpiName())}));
  // Each instance's objects link to its own library's text.
  const source_link* ya =
      linkTo(c, T::uhdmlogic_net, "y", vpiOriginShared, "work@top.u_a");
  const source_link* yb =
      linkTo(c, T::uhdmlogic_net, "y", vpiOriginShared, "work@top.u_b");
  ASSERT_NE(ya, nullptr);
  ASSERT_NE(yb, nullptr);
  EXPECT_EQ(ya->Source_node()->Source_file(), fa);
  EXPECT_EQ(yb->Source_node()->Source_file(), fb);
  // The library clause names both, as written.
  const source_node* clause =
      findNode(ft, vpiSrcVhdlLibraryClause, "lib_a, lib_b");
  ASSERT_NE(clause, nullptr);
  EXPECT_EQ(textOf(clause), "library lib_a, lib_b;");
}

TEST(SourceViewPp, VhdlConfiguration) {
  const std::string vhdl =
      "entity Leaf is port (A : in bit; Y : out bit); end;\n"
      "architecture Plain of Leaf is begin Y <= A; end;\n"
      "architecture Inverted of Leaf is begin Y <= not A; end;\n"
      "entity Top is port (I : in bit; O : out bit); end;\n"
      "architecture S of Top is\n"
      "  component Leaf is port (A : in bit; Y : out bit); end component;\n"
      "begin\n"
      "  U_L : Leaf port map (A => I, Y => O);\n"
      "end;\n"
      "configuration Top_Cfg of Top is\n"
      "  for S\n"
      "    for U_L : Leaf use entity work.Leaf(Plain); end for;\n"
      "  end for;\n"
      "end configuration;\n";
  // The configuration is the top (a plain `-top Top` takes the default
  // binding, Inverted).
  Compiled c({{"t.vhd", vhdl}}, {"-elabuhdm", "-top", "Top_Cfg"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("t.vhd");
  ASSERT_NE(f, nullptr);
  const source_node* cfg = findNode(f, vpiSrcVhdlConfiguration, "Top_Cfg");
  ASSERT_NE(cfg, nullptr);
  EXPECT_EQ(textOf(cfg).substr(0, 30), "configuration Top_Cfg of Top i");
  const auto specs = findNodes(f, vpiSrcVhdlConfigSpec, "U_L");
  ASSERT_EQ(specs.size(), 1u);
  EXPECT_EQ(textOf(specs[0]),
            "for U_L : Leaf use entity work.Leaf(Plain); end for;");
  // Both architectures are records; the configured one is what the
  // instance elaborates (the default binding would take the last one
  // analyzed, Inverted).
  ASSERT_NE(findNode(f, vpiSrcVhdlArchitecture, "Plain"), nullptr);
  ASSERT_NE(findNode(f, vpiSrcVhdlArchitecture, "Inverted"), nullptr);
  bool plain = false;
  for (const source_link* l : c.links()) {
    if (l->Linked_object()->UhdmType() != T::uhdmcont_assign ||
        l->VpiInstancePath() != "work@top.u_l")
      continue;
    EXPECT_EQ(textOf(l->Source_node()), "Y <= A;");
    plain = true;
  }
  EXPECT_TRUE(plain);
}

TEST(SourceViewPp, VhdlCaseAsWritten) {
  // The same names spelled in several cases: UHDM keeps one lowercase
  // name, each record keeps its own spelling.
  const std::string vhdl =
      "ENTITY Mixed_Case IS PORT (Data_In : IN BIT; DATA_OUT : OUT BIT); "
      "END;\n"
      "Architecture RTL of MIXED_CASE is\n"
      "  Signal Count_Q : Bit;\n"
      "begin\n"
      "  COUNT_Q <= data_in;\n"
      "  Data_Out <= count_q;\n"
      "end;\n";
  Compiled c({{"m.vhd", vhdl}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("m.vhd");
  ASSERT_NE(f, nullptr);
  ASSERT_NE(findNode(f, vpiSrcVhdlEntity, "Mixed_Case"), nullptr);
  ASSERT_NE(findNode(f, vpiSrcVhdlArchitecture, "RTL"), nullptr);
  ASSERT_NE(findNode(f, vpiSrcVhdlSignalDecl, "Count_Q"), nullptr);
  // An assignment keeps its target as written; it is named by no label.
  ASSERT_EQ(assignsTo(f, vpiSrcVhdlConcurrentAssign, "COUNT_Q").size(), 1u);
  ASSERT_EQ(assignsTo(f, vpiSrcVhdlConcurrentAssign, "Data_Out").size(), 1u);
  EXPECT_TRUE(findNodes(f, vpiSrcVhdlConcurrentAssign, "COUNT_Q").empty());
  const source_link* q = linkTo(c, T::uhdmlogic_net, "count_q", vpiOriginExact);
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(textOf(q->Source_node()), "Count_Q");
  const source_link* out =
      linkTo(c, T::uhdmlogic_net, "data_out", vpiOriginExact);
  ASSERT_NE(out, nullptr);
  EXPECT_EQ(textOf(out->Source_node()), "DATA_OUT");
}

}  // namespace
}  // namespace SURELOG::srcview
