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

// Source view, bytes: every file Surelog read is in the restored view, byte
// for byte, whatever its encoding and line endings; the records stay on the
// right bytes around them.

#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "SourceViewTestUtil.h"

namespace SURELOG::srcview {
namespace {

using UHDM::source_file;
using UHDM::source_node;

// Compiles one design, checks the invariants and the round trip, and checks
// that the module `top`'s name node and the net `w`'s name node are where
// they are written.
void checkSvFile(const std::string& name, const std::string& bytes,
                 int32_t encoding) {
  Compiled c({{name, bytes}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file(name);
  ASSERT_NE(f, nullptr);
  EXPECT_EQ(f->VpiSourceContent(), bytes);
  EXPECT_EQ(f->VpiEncoding(), encoding);
  EXPECT_EQ(f->VpiLanguage(), kLangSv);
  EXPECT_FALSE(f->VpiSynthetic());
  const source_node* m = findNode(f, vpiSrcSvModule, "top");
  ASSERT_NE(m, nullptr);
  ASSERT_EQ(nameNodes(m).size(), 1u);
  EXPECT_EQ(nameNodes(m)[0]->VpiStartOffset(), bytes.find("top"));
  const source_node* w = findNode(f, vpiSrcSvNetDecl, "w");
  ASSERT_NE(w, nullptr);
  EXPECT_EQ(textOf(w).substr(0, 4), "wire");
  ASSERT_EQ(nameNodes(w).size(), 1u);
  EXPECT_EQ(nameNodes(w)[0]->VpiStartOffset(), bytes.find("w;"));
  // The continuous assignment ends with its semicolon.
  const auto a = findNodes(f, vpiSrcSvContAssign, "");
  ASSERT_EQ(a.size(), 1u);
  EXPECT_EQ(textOf(a[0]), "assign w = 1'b1;");
}

TEST(SourceViewBytes, PlainLf) {
  checkSvFile("plain.sv",
              "module top;\n  wire w;\n  assign w = 1'b1;\nendmodule\n",
              vpiEncodingUtf8);
}

TEST(SourceViewBytes, Crlf) {
  checkSvFile("crlf.sv",
              "module top;\r\n  wire w;\r\n  assign w = 1'b1;\r\nendmodule\r\n",
              vpiEncodingUtf8);
}

TEST(SourceViewBytes, MixedLineEndings) {
  checkSvFile("mixed.sv",
              "module top;\r\n  wire w;\n\r\n  assign w = 1'b1;\nendmodule\r\n",
              vpiEncodingUtf8);
}

TEST(SourceViewBytes, CrOnly) {
  // Old Mac line endings: the bytes are kept whatever the lines are.
  const std::string bytes =
      "module top;\r  wire w;\r  assign w = 1'b1;\rendmodule\r";
  Compiled c({{"cr.sv", bytes}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("cr.sv");
  ASSERT_NE(f, nullptr);
  EXPECT_EQ(f->VpiSourceContent(), bytes);
}

TEST(SourceViewBytes, Tabs) {
  checkSvFile("tabs.sv",
              "module\ttop;\n\twire\t\tw;\n\t\tassign w = 1'b1;\t\nendmodule\n",
              vpiEncodingUtf8);
}

TEST(SourceViewBytes, Utf8Bom) {
  checkSvFile("bom.sv",
              "\xEF\xBB\xBFmodule top;\n  wire w;\n  assign w = 1'b1;\n"
              "endmodule\n",
              vpiEncodingUtf8Bom);
}

TEST(SourceViewBytes, Utf8CommentsAndStrings) {
  // Multi-byte characters before the records on the same line.
  checkSvFile("utf8.sv",
              "// caf\xC3\xA9 \xE2\x82\xAC \xF0\x9F\x98\x80\nmodule top; /* "
              "\xC3\xA9 */\n  wire w; // \xE2\x82\xAC\n  assign w = 1'b1;\n"
              "endmodule\n",
              vpiEncodingUtf8);
}

TEST(SourceViewBytes, Latin1Comment) {
  checkSvFile("latin1.sv",
              "// \xE9t\xE9 \xE0 la plage\nmodule top; // \xFC\n  wire w;\n"
              "  assign w = 1'b1;\nendmodule\n",
              vpiEncodingLatin1);
}

TEST(SourceViewBytes, NoTrailingNewline) {
  checkSvFile("nonl.sv",
              "module top;\n  wire w;\n  assign w = 1'b1;\nendmodule",
              vpiEncodingUtf8);
}

TEST(SourceViewBytes, VeryLongLine) {
  // 60000 bytes of comment, then the module on the same line.
  const std::string bytes = "/*" + std::string(60000, 'x') +
                            "*/ module top; wire w; assign w = 1'b1; "
                            "endmodule\n";
  checkSvFile("long.sv", bytes, vpiEncodingUtf8);
}

// A line longer than 65535 bytes: every column after it is still placed
// (columns are 32 bits, #4601).
TEST(SourceViewBytes, LineLongerThan64K) {
  const std::string bytes = "/*" + std::string(70000, 'x') +
                            "*/ module top; wire w; assign w = 1'b1; "
                            "endmodule\n";
  checkSvFile("long.sv", bytes, vpiEncodingUtf8);
}

TEST(SourceViewBytes, EmptyFile) {
  const std::string top =
      "module top;\n  wire w;\n  assign w = 1'b1;\nendmodule\n";
  Compiled c({{"empty.sv", ""}, {"top.sv", top}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* e = c.file("empty.sv");
  ASSERT_NE(e, nullptr);
  EXPECT_EQ(e->VpiSourceContent(), "");
  EXPECT_EQ(e->VpiContentHash(), fnv1a64(""));
  EXPECT_TRUE(nodes(e).empty());
  ASSERT_NE(c.file("top.sv"), nullptr);
  EXPECT_EQ(c.file("top.sv")->VpiSourceContent(), top);
}

TEST(SourceViewBytes, FileOrderLanguageAndHash) {
  const std::string a = "module a; endmodule\n";
  const std::string b = "module b; endmodule\n";
  const std::string v = "entity e is end;\narchitecture r of e is begin end;\n";
  Compiled c({{"a.sv", a}, {"e.vhd", v}, {"b.sv", b}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* fa = c.file("a.sv");
  const source_file* fe = c.file("e.vhd");
  const source_file* fb = c.file("b.sv");
  ASSERT_NE(fa, nullptr);
  ASSERT_NE(fe, nullptr);
  ASSERT_NE(fb, nullptr);
  EXPECT_EQ(fa->VpiLanguage(), kLangSv);
  EXPECT_EQ(fb->VpiLanguage(), kLangSv);
  EXPECT_EQ(fe->VpiLanguage(), kLangVhdl);
  EXPECT_EQ(fe->VhpiLibLogicalNameP(), "work");
  EXPECT_EQ(fa->VpiContentHash(), fnv1a64(a));
  EXPECT_EQ(fb->VpiContentHash(), fnv1a64(b));
  EXPECT_EQ(fe->VpiContentHash(), fnv1a64(v));
  EXPECT_NE(fa->VpiContentHash(), fb->VpiContentHash());
}

TEST(SourceViewBytes, IncludedFiles) {
  // A nested include, in a directory found through +incdir.
  const std::string outer =
      "`include \"inner.svh\"\nlocalparam int A = B + 1;\n";
  const std::string inner = "localparam int B = 2;\r\n";
  const std::string top =
      "module top;\n`include \"outer.svh\"\n  wire [A-1:0] w;\n"
      "  assign w = 1'b1;\nendmodule\n";
  Compiled c({{"inc/outer.svh", outer, false},
              {"inc/deep/inner.svh", inner, false},
              {"top.sv", top}},
             {"-elabuhdm", "+incdir+@DIR@/inc+@DIR@/inc/deep"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* fo = c.file("outer.svh");
  const source_file* fi = c.file("inner.svh");
  const source_file* ft = c.file("top.sv");
  ASSERT_NE(fo, nullptr);
  ASSERT_NE(fi, nullptr);
  ASSERT_NE(ft, nullptr);
  EXPECT_EQ(fo->VpiSourceContent(), outer);
  EXPECT_EQ(fi->VpiSourceContent(), inner);
  EXPECT_EQ(ft->VpiSourceContent(), top);
  // The parameters declared in the included files are records there.
  const source_node* b = findNode(fi, vpiSrcSvParamDecl, "B");
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(textOf(b), "localparam int B = 2;");
  const source_node* a = findNode(fo, vpiSrcSvParamDecl, "A");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(textOf(a), "localparam int A = B + 1;");
}

TEST(SourceViewBytes, SyntheticBindFile) {
  // A VHDL instance of a SystemVerilog module: Surelog writes the binding
  // module, and the view holds it, marked synthetic.
  const std::string leaf =
      "module sv_leaf (input logic a, output logic y);\n  assign y = a;\n"
      "endmodule\n";
  const std::string top =
      "library ieee;\nuse ieee.std_logic_1164.all;\n"
      "entity T is port (I : in std_logic; O : out std_logic); end;\n"
      "architecture R of T is begin\n"
      "  U : entity work.sv_leaf port map (a => I, y => O);\nend;\n";
  Compiled c({{"t.vhd", top}, {"sv_leaf.sv", leaf}},
             {"-elabuhdm", "-top", "T"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* bind = c.file("vhdl_sv_bind.sv");
  ASSERT_NE(bind, nullptr);
  EXPECT_TRUE(bind->VpiSynthetic());
  EXPECT_EQ(bind->VpiLanguage(), kLangSv);
  EXPECT_NE(bind->VpiSourceContent().find("sv_leaf"), std::string::npos);
  EXPECT_FALSE(c.file("t.vhd")->VpiSynthetic());
  EXPECT_FALSE(c.file("sv_leaf.sv")->VpiSynthetic());
  // Its records are synthetic, and so are the links to them.
  const source_node* inst = findNode(bind, vpiSrcSvInstantiation, "sv_leaf");
  ASSERT_NE(inst, nullptr);
  for (const UHDM::source_link* l : c.links())
    if (l->Source_node()->Source_file() == bind) {
      EXPECT_EQ(l->VpiOriginKind(), vpiOriginSynthetic);
    }
}

void checkVhdlFile(const std::string& bytes, int32_t encoding) {
  Compiled c({{"e.vhd", bytes}}, {"-elabuhdm"});
  checkInvariants(c);
  checkRoundTrip(c);
  const source_file* f = c.file("e.vhd");
  ASSERT_NE(f, nullptr);
  EXPECT_EQ(f->VpiSourceContent(), bytes);
  EXPECT_EQ(f->VpiEncoding(), encoding);
  EXPECT_EQ(f->VpiLanguage(), kLangVhdl);
  const source_node* s = findNode(f, vpiSrcVhdlSignalDecl, "Sig");
  ASSERT_NE(s, nullptr);
  EXPECT_EQ(textOf(s), "signal Sig : bit;");
  ASSERT_EQ(nameNodes(s).size(), 1u);
  EXPECT_EQ(nameNodes(s)[0]->VpiStartOffset(), bytes.find("Sig"));
  const source_node* e = findNode(f, vpiSrcVhdlEntity, "E");
  ASSERT_NE(e, nullptr);
  EXPECT_EQ(textOf(e).substr(0, 6), "entity");
  EXPECT_EQ(textOf(e).back(), ';');
}

TEST(SourceViewBytes, VhdlUtf8Bom) {
  checkVhdlFile(
      "\xEF\xBB\xBF-- bom\nentity E is end;\narchitecture A of E is\n"
      "  signal Sig : bit;\nbegin\nend;\n",
      vpiEncodingUtf8Bom);
}

TEST(SourceViewBytes, VhdlLatin1) {
  checkVhdlFile(
      "-- \xE9\xE9\xE9\nentity E is end; -- \xFC\narchitecture A of E is\n"
      "  signal Sig : bit; -- \xE0\nbegin\nend;\n",
      vpiEncodingLatin1);
}

TEST(SourceViewBytes, VhdlUtf8CrlfTabsNoFinalNewline) {
  checkVhdlFile(
      "-- \xE2\x82\xAC\r\nentity E is end;\r\n\tarchitecture A of E is\r\n"
      "\t\tsignal Sig : bit;\r\nbegin\r\nend;",
      vpiEncodingUtf8);
}

TEST(SourceViewBytes, NoViewWithoutOption) {
  Compiled c({{"t.sv", "module top; endmodule\n"}}, {"-elabuhdm"},
             /*sourceView=*/false);
  ASSERT_TRUE(c.ok());
  EXPECT_EQ(c.view(), nullptr);
}

TEST(SourceViewBytes, IncludedListSeparators) {
  // An included fragment that holds a list separator while the list is in
  // the including file (#4720): `.a(x),` closes one connection and opens
  // the next.  The comma is in no node of the fragment's file -- the list's
  // node is in top.sv -- and the check must still accept it.
  struct Case {
    const char* name;
    std::string fragment;
    std::string top;
  };
  const std::string pass2 =
      "module pass(input wire a, input wire b, output wire y);\n"
      "  assign y = a & b;\nendmodule\n";
  const std::vector<Case> cases = {
      {"named", ".a(x), .b(x),\n",
       pass2 + "module top(input wire x, output wire z);\n  pass u (\n"
               "`include \"pin.svh\"\n    .y(z));\nendmodule\n"},
      {"leading", ", .b(x)\n",
       pass2 + "module top(input wire x, output wire z);\n  pass u (.a(x)\n"
               "`include \"pin.svh\"\n    , .y(z));\nendmodule\n"},
      {"ordered", "x, x,\n",
       pass2 + "module top(input wire x, output wire z);\n  pass u (\n"
               "`include \"pin.svh\"\n    z);\nendmodule\n"},
      {"ansi", "input wire a,\n",
       "module top(\n`include \"pin.svh\"\n  output wire z);\n"
       "  assign z = a;\nendmodule\n"},
      {"param_ports", "parameter P = 1,\n",
       "module top #(\n`include \"pin.svh\"\n  parameter Q = 2)\n"
       "  (output wire [3:0] z);\n  assign z = P + Q;\nendmodule\n"},
      {"param_values", ".P(1),\n",
       "module m #(parameter P = 0, parameter Q = 0)\n"
       "  (output wire [3:0] z);\n  assign z = P + Q;\nendmodule\n"
       "module top(output wire [3:0] z);\n  m #(\n`include \"pin.svh\"\n"
       "    .Q(2)) u (z);\nendmodule\n"},
      {"concatenation", "x,\n",
       "module top(input wire x, output wire [1:0] z);\n  assign z = {\n"
       "`include \"pin.svh\"\n    x};\nendmodule\n"},
  };
  for (const Case& k : cases) {
    SCOPED_TRACE(k.name);
    Compiled c({{"inc/pin.svh", k.fragment, false}, {"top.sv", k.top}},
               {"-elabuhdm", "-top", "top", "+incdir+@DIR@/inc"});
    checkInvariants(c);
    checkRoundTrip(c);
    const source_file* f = c.file("pin.svh");
    ASSERT_NE(f, nullptr);
    EXPECT_EQ(f->VpiSourceContent(), k.fragment);
  }
}

}  // namespace
}  // namespace SURELOG::srcview
