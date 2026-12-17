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

// Source transforms driven by the restored source view alone: each one
// finds what to edit through links, node spans and regions, splices the
// bytes, recompiles, and checks that the new design is exactly the intended
// change -- the text is the expected text, the design objects outside the
// edit are unchanged.

#include <gtest/gtest.h>

#include <algorithm>
#include <cctype>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "SourceViewTestUtil.h"

namespace SURELOG {
namespace srcview {
namespace {

using UHDM::source_file;
using UHDM::source_link;
using UHDM::source_node;
using UHDM::source_region;
using T = UHDM::UHDM_OBJECT_TYPE;

std::string lower(std::string_view s) {
  std::string out(s);
  std::transform(out.begin(), out.end(), out.begin(),
                 [](unsigned char ch) { return std::tolower(ch); });
  return out;
}

// The offsets of every whole-word spelling of `word` in `text` (any case
// for VHDL).
std::vector<uint32_t> wordOffsets(std::string_view text, std::string_view word,
                                  bool anyCase = false) {
  const std::string t = anyCase ? lower(text) : std::string(text);
  const std::string w = anyCase ? lower(word) : std::string(word);
  auto isId = [](char ch) {
    return std::isalnum(static_cast<unsigned char>(ch)) || ch == '_' ||
           ch == '$';
  };
  std::vector<uint32_t> out;
  for (size_t p = t.find(w); p != std::string::npos; p = t.find(w, p + 1))
    if ((p == 0 || !isId(t[p - 1])) &&
        (p + w.size() >= t.size() || !isId(t[p + w.size()])))
      out.push_back(static_cast<uint32_t>(p));
  return out;
}

std::vector<uint32_t> startsOf(const std::vector<Splice>& edits,
                               std::string_view file) {
  std::vector<uint32_t> out;
  for (const Splice& e : edits)
    if (e.file == file) out.push_back(e.start);
  std::sort(out.begin(), out.end());
  return out;
}

// The module instance (definition or elaborated) an object belongs to.
const UHDM::module_inst* moduleOf(const UHDM::any* o) {
  for (const UHDM::any* p = o; p != nullptr; p = p->VpiParent())
    if (p->UhdmType() == T::uhdmmodule_inst)
      return static_cast<const UHDM::module_inst*>(p);
  return nullptr;
}

// The definition name of the module an object is declared in: for a port
// of an instance statement (a ref_module), the instantiated module's.
std::string_view declaringDefinition(const UHDM::any* o) {
  if (o->VpiParent() != nullptr &&
      o->VpiParent()->UhdmType() == T::uhdmref_module)
    return static_cast<const UHDM::ref_module*>(o->VpiParent())->VpiDefName();
  const UHDM::module_inst* m = moduleOf(o);
  return m ? m->VpiDefName() : std::string_view();
}

// Every elaborated module instance, by full path.
std::map<std::string, const UHDM::module_inst*> elaboratedInstances(
    const Compiled& c) {
  std::map<std::string, const UHDM::module_inst*> out;
  std::vector<const UHDM::module_inst*> stack;
  if (c.design() && c.design()->TopModules())
    stack.assign(c.design()->TopModules()->begin(),
                 c.design()->TopModules()->end());
  while (!stack.empty()) {
    const UHDM::module_inst* m = stack.back();
    stack.pop_back();
    if (m->Modules())
      stack.insert(stack.end(), m->Modules()->begin(), m->Modules()->end());
    out[std::string(m->VpiFullName())] = m;
  }
  return out;
}

// What an expression is, without its object ids and locations.
std::string exprText(const UHDM::any* e) {
  if (e == nullptr) return "<none>";
  if (e->UhdmType() == T::uhdmconstant)
    return std::string(static_cast<const UHDM::constant*>(e)->VpiValue());
  if (e->UhdmType() == T::uhdmref_obj) return std::string(e->VpiName());
  if (const auto* p = ::any_cast<const UHDM::part_select*>(e))
    return StrCat(p->VpiName(), "[", exprText(p->Left_range()), ":",
                  exprText(p->Right_range()), "]");
  return StrCat("<type ", static_cast<int>(e->UhdmType()), ">");
}

// For every elaborated instance below the tops: its ports and what each is
// connected to.
std::map<std::string, std::vector<std::string>> portConnections(
    const Compiled& c) {
  std::map<std::string, std::vector<std::string>> out;
  for (const auto& [path, m] : elaboratedInstances(c)) {
    if (path.find('.') == std::string::npos) continue;
    std::vector<std::string>& ports = out[path];
    if (m->Ports())
      for (const UHDM::port* p : *m->Ports())
        ports.push_back(StrCat(p->VpiName(), "=", exprText(p->High_conn())));
  }
  return out;
}

// The value parameter `name` of instance `path` is elaborated with.
std::string instanceParam(const Compiled& c, const std::string& path,
                          std::string_view name) {
  const auto insts = elaboratedInstances(c);
  auto it = insts.find(path);
  if (it == insts.end() || it->second->Param_assigns() == nullptr)
    return "<no instance>";
  for (const UHDM::param_assign* pa : *it->second->Param_assigns())
    if (pa->Lhs() && pa->Lhs()->VpiName() == name) return exprText(pa->Rhs());
  return "<no parameter>";
}

// The splice that deletes node `n` with its indentation and its line ending
// when it is alone on its line(s).
Splice deleteLines(const Compiled& c, const source_node* n) {
  const std::string_view b = n->Source_file()->VpiSourceContent();
  uint32_t s = n->VpiStartOffset();
  uint32_t e = n->VpiEndOffset();
  uint32_t ls = s;
  while (ls > 0 && (b[ls - 1] == ' ' || b[ls - 1] == '\t')) --ls;
  uint32_t le = e;
  while (le < b.size() && (b[le] == ' ' || b[le] == '\t')) ++le;
  const bool lineStart = ls == 0 || b[ls - 1] == '\n' || b[ls - 1] == '\r';
  const bool lineEnd = le == b.size() || b[le] == '\n' || b[le] == '\r';
  if (lineStart && lineEnd) {
    s = ls;
    e = le;
    if (e < b.size() && b[e] == '\r') ++e;
    if (e < b.size() && b[e] == '\n') ++e;
  }
  return {srcName(c, n->Source_file()), s, e, ""};
}

// The line ending used after offset `at`, and the indentation of the line
// that holds it.
std::pair<std::string, std::string> lineStyle(std::string_view b, uint32_t at) {
  uint32_t ls = at;
  while (ls > 0 && b[ls - 1] != '\n' && b[ls - 1] != '\r') --ls;
  uint32_t i = ls;
  while (i < b.size() && (b[i] == ' ' || b[i] == '\t')) ++i;
  const size_t nl = b.find_first_of("\r\n", at);
  std::string eol = "\n";
  if (nl != std::string_view::npos && b[nl] == '\r')
    eol = nl + 1 < b.size() && b[nl + 1] == '\n' ? "\r\n" : "\r";
  return {eol, std::string(b.substr(ls, i - ls))};
}

// Inserts `text` as a new line after the line holding the end of `n`, with
// that line's indentation and line ending.
Splice insertLineAfter(const Compiled& c, const source_node* n,
                       const std::string& text) {
  const std::string_view b = n->Source_file()->VpiSourceContent();
  const auto [eol, indent] = lineStyle(b, n->VpiStartOffset());
  size_t e = b.find_first_of("\r\n", n->VpiEndOffset());
  e = e == std::string_view::npos ? b.size() : e + eol.size();
  const uint32_t at = static_cast<uint32_t>(e);
  return {srcName(c, n->Source_file()), at, at, indent + text + eol};
}

// The children of `n` that are names or references spelled `name` (VHDL: in
// any case).
std::vector<const source_node*> identifiersIn(const source_node* n,
                                              std::string_view name,
                                              bool anyCase = false) {
  std::vector<const source_node*> out;
  for (const source_node* k : children(n))
    if ((k->VpiSourceKind() == vpiSrcName ||
         k->VpiSourceKind() == vpiSrcReference) &&
        (anyCase ? lower(textOf(k)) == lower(name) : textOf(k) == name))
      out.push_back(k);
  return out;
}

const char* const kSvHier =
    "module leaf #(parameter int W = 2)\n"
    "  (input logic [W-1:0] a, output logic [W-1:0] y);\n"
    "  assign y = ~a;\n"
    "endmodule : leaf\n"
    "module mid (input logic [3:0] i, output logic [3:0] o);\n"
    "  leaf #(.W(4)) u_m (.a(i), .y(o));\n"
    "endmodule\n"
    "module top (input logic clk, input logic [3:0] din,\n"
    "            output logic [3:0] q1, q2, q3, q4, q5);\n"
    "  logic [3:0] data_r;\n"
    "  logic [3:0] tmp;\n"
    "  logic [3:0] a;\n"
    "  assign tmp = din ^ data_r;\n"
    "  assign a = din;\n"
    "  always_ff @(posedge clk) data_r <= tmp;\n"
    "  leaf #(.W(4)) u_a (.a(data_r), .y(q1));\n"
    "  leaf #(4) u_b (data_r, q2);\n"
    "  mid u_c (.i(data_r[3:0]), .o(q3));\n"
    "  leaf #(.W(4)) u_d (.a(tmp), .y(q4));\n"
    "  leaf #(.W(4)) u_e (.a, .y(q5));\n"
    "endmodule\n";

std::vector<std::string> svArgs() { return {"-elabuhdm", "-top", "top"}; }

TEST(SourceTransform, SvRenameSignalEverywhere) {
  Compiled c({{"d.sv", kSvHier}}, svArgs());
  checkInvariants(c);
  // The declaration and every reference to it, from the links alone.
  const auto decls =
      objectsNamed(c, {T::uhdmlogic_net, T::uhdmlogic_var}, "data_r");
  ASSERT_FALSE(decls.empty());
  const auto edits = splicesFor(c, renameNodes(c, decls), "state_q");
  // They are every spelling of the name, and nothing else.
  EXPECT_EQ(startsOf(edits, "d.sv"), wordOffsets(kSvHier, "data_r"));
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_TRUE(sameDesign(after->designDump(),
                         replaceWord(c.designDump(), "data_r", "state_q")));
}

TEST(SourceTransform, SvRenameModuleAndInstances) {
  Compiled c({{"d.sv", kSvHier}}, svArgs());
  checkInvariants(c);
  std::vector<const source_node*> nodes;
  // The definition: its name, and the name its end label repeats.
  const source_link* def = definitionLink(c, "work@leaf");
  ASSERT_NE(def, nullptr);
  for (const source_node* n : identifiersIn(def->Source_node(), "leaf"))
    nodes.push_back(n);
  // Each instance statement: the module name its instantiation starts with.
  std::set<const source_node*> statements;
  for (const source_link* l : c.links()) {
    const UHDM::any* o = l->Linked_object();
    std::string_view def;
    if (o->UhdmType() == T::uhdmref_module)
      def = static_cast<const UHDM::ref_module*>(o)->VpiDefName();
    else if (o->UhdmType() == T::uhdmmodule_inst &&
             l->VpiOriginKind() == vpiOriginShared)
      def = static_cast<const UHDM::module_inst*>(o)->VpiDefName();
    if (def != "work@leaf") continue;
    const source_node* n = l->Source_node();
    while (n && n->VpiSourceKind() != vpiSrcSvInstantiation) n = parentNode(n);
    if (n) statements.insert(n);
  }
  EXPECT_EQ(statements.size(), 5u);
  for (const source_node* st : statements) {
    const auto names = identifiersIn(st, "leaf");
    ASSERT_EQ(names.size(), 1u);
    EXPECT_EQ(names[0]->VpiStartOffset(), st->VpiStartOffset());
    nodes.push_back(names[0]);
  }
  const auto edits = splicesFor(c, nodes, "unit_x");
  EXPECT_EQ(startsOf(edits, "d.sv"), wordOffsets(kSvHier, "leaf"));
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_TRUE(sameDesign(after->designDump(),
                         replaceWord(c.designDump(), "leaf", "unit_x")));
}

TEST(SourceTransform, SvRenamePortAcrossHierarchy) {
  Compiled c({{"d.sv", kSvHier}}, svArgs());
  checkInvariants(c);
  // The port of leaf, its net, and every reference to them in leaf.
  std::set<const UHDM::any*> decls;
  for (const UHDM::any* o :
       objectsNamed(c, {T::uhdmport, T::uhdmlogic_net, T::uhdmlogic_var}, "a"))
    if (declaringDefinition(o) == "work@leaf") decls.insert(o);
  // The connections to it: the formal of a named one is a reference to the
  // port (the instance's low connection is located there), so the rename
  // finds it; a .name one must become named, `.a_in(a)`.
  std::vector<const source_node*> conns;
  for (const source_link* l : c.links())
    if (decls.count(l->Linked_object()) &&
        (l->Source_node()->VpiSourceKind() == vpiSrcSvNamedConn ||
         l->Source_node()->VpiSourceKind() == vpiSrcSvDotNameConn))
      conns.push_back(l->Source_node());
  ASSERT_EQ(conns.size(), 4u);
  auto within = [](const source_node* n, const source_node* outer) {
    return n->VpiStartOffset() >= outer->VpiStartOffset() &&
           n->VpiEndOffset() <= outer->VpiEndOffset();
  };
  std::vector<Splice> edits;
  for (const source_node* n : renameNodes(c, decls)) {
    bool inDotName = false;
    for (const source_node* k : conns)
      inDotName |= k->VpiSourceKind() == vpiSrcSvDotNameConn && within(n, k);
    if (!inDotName) edits.push_back(spliceAt(c, n, "a_in"));
  }
  for (const source_node* k : conns) {
    if (k->VpiSourceKind() == vpiSrcSvDotNameConn) {
      edits.push_back(spliceAt(c, k, ".a_in(a)"));
      continue;
    }
    // The formal, just after the dot, is among the edits.
    const uint32_t formal = k->VpiStartOffset() + 1;
    EXPECT_EQ(std::count_if(edits.begin(), edits.end(),
                            [&](const Splice& e) { return e.start == formal; }),
              1)
        << textOf(k);
  }
  const Sources edited = applySplices(c, edits);
  std::string expected = kSvHier;
  for (auto [from, to] :
       {std::pair{"logic [W-1:0] a,", "logic [W-1:0] a_in,"},
        std::pair{"~a;", "~a_in;"}, std::pair{".a(i)", ".a_in(i)"},
        std::pair{".a(data_r)", ".a_in(data_r)"},
        std::pair{".a(tmp)", ".a_in(tmp)"}, std::pair{"(.a, ", "(.a_in(a), "}})
    expected.replace(expected.find(from), std::string_view(from).size(), to);
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  // Every instance of leaf has the renamed port, connected as before; the
  // others did not change.
  auto before = portConnections(c);
  for (auto& [path, ports] : before)
    for (std::string& p : ports)
      if (p.rfind("a=", 0) == 0 && path != "work@top.u_c")
        p = "a_in" + p.substr(1);
  EXPECT_EQ(portConnections(*after), before);
  EXPECT_EQ(instanceBlocks(after->designDump()).at("work@top.u_c"),
            instanceBlocks(c.designDump()).at("work@top.u_c"));
}

TEST(SourceTransform, SvParameterAtOneInstance) {
  Compiled c({{"d.sv", kSvHier}}, svArgs());
  checkInvariants(c);
  // u_a's own override, from its elaborated instance.
  const source_link* ua =
      linkTo(c, T::uhdmmodule_inst, "u_a", vpiOriginShared, "work@top.u_a");
  ASSERT_NE(ua, nullptr);
  const source_node* stmt = parentNode(ua->Source_node());
  ASSERT_NE(stmt, nullptr);
  const auto overrides = children(stmt, vpiSrcSvNamedParam);
  ASSERT_EQ(overrides.size(), 1u);
  ASSERT_EQ(textOf(overrides[0]), ".W(4)");
  const std::vector<Splice> edits{spliceAt(c, overrides[0], ".W(3)")};
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  // Only u_a elaborates differently.
  const auto old = instanceBlocks(c.designDump());
  const auto now = instanceBlocks(after->designDump());
  ASSERT_EQ(old.size(), now.size());
  std::set<std::string> changed;
  for (const auto& [path, block] : old) {
    ASSERT_TRUE(now.count(path)) << path;
    if (now.at(path) != block) changed.insert(path);
  }
  EXPECT_EQ(changed, (std::set<std::string>{"work@top.u_a"}));
  EXPECT_EQ(instanceParam(c, "work@top.u_a", "W"), "UINT:4");
  EXPECT_EQ(instanceParam(*after, "work@top.u_a", "W"), "UINT:3");
  EXPECT_EQ(instanceParam(*after, "work@top.u_d", "W"), "UINT:4");
}

TEST(SourceTransform, SvAddPortAndConnections) {
  Compiled c({{"d.sv", kSvHier}}, svArgs());
  checkInvariants(c);
  std::vector<Splice> edits;
  // The port, after leaf's last one.
  const source_link* def = definitionLink(c, "work@leaf");
  ASSERT_NE(def, nullptr);
  const auto ports = children(def->Source_node(), vpiSrcSvPortDecl);
  ASSERT_EQ(ports.size(), 2u);
  edits.push_back({"d.sv", ports.back()->VpiEndOffset(),
                   ports.back()->VpiEndOffset(), ", input logic en"});
  // A connection in every instance of leaf, in the instance's own style.
  std::set<const source_node*> instances;
  for (const source_link* l : c.links()) {
    const UHDM::any* o = l->Linked_object();
    if (o->UhdmType() == T::uhdmmodule_inst &&
        l->VpiOriginKind() == vpiOriginShared &&
        static_cast<const UHDM::module_inst*>(o)->VpiDefName() == "work@leaf")
      instances.insert(l->Source_node());
  }
  EXPECT_EQ(instances.size(), 5u);
  for (const source_node* inst : instances) {
    const source_node* last = nullptr;
    for (const source_node* k : children(inst))
      if (k->VpiSourceKind() >= vpiSrcSvNamedConn &&
          k->VpiSourceKind() <= vpiSrcSvWildcardConn)
        last = k;
    ASSERT_NE(last, nullptr);
    const bool ordered = last->VpiSourceKind() == vpiSrcSvOrderedConn;
    edits.push_back({"d.sv", last->VpiEndOffset(), last->VpiEndOffset(),
                     ordered ? ", 1'b1" : ", .en(1'b1)"});
  }
  const Sources edited = applySplices(c, edits);
  std::string expected = kSvHier;
  for (auto [from, to] : {std::pair{"output logic [W-1:0] y)",
                                    "output logic [W-1:0] y, input logic en)"},
                          std::pair{".y(o))", ".y(o), .en(1'b1))"},
                          std::pair{".y(q1))", ".y(q1), .en(1'b1))"},
                          std::pair{"(data_r, q2)", "(data_r, q2, 1'b1)"},
                          std::pair{".y(q4))", ".y(q4), .en(1'b1))"},
                          std::pair{".y(q5))", ".y(q5), .en(1'b1))"}})
    expected.replace(expected.find(from), std::string_view(from).size(), to);
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  auto before = portConnections(c);
  for (auto& [path, ports] : before)
    if (path != "work@top.u_c") ports.push_back("en=BIN:1");
  EXPECT_EQ(portConnections(*after), before);
}

// A CRLF file: what is deleted is whole lines, and the lines around them
// keep their endings.
const char* const kCrlf =
    "module top (input logic clk, input logic [3:0] din, output logic [3:0] "
    "q);\r\n"
    "  logic [3:0] tmp, keep;\r\n"
    "  assign tmp = din + 4'd1;\r\n"
    "  assign keep = din;\r\n"
    "\t always_ff @(posedge clk) q <= tmp;   \r\n"
    "  always_comb begin end\r\n"
    "endmodule\r\n";

TEST(SourceTransform, SvDeleteStatement) {
  Compiled c({{"t.sv", kCrlf}}, {"-elabuhdm"});
  checkInvariants(c);
  const source_node* target = nullptr;
  for (const source_link* l : c.links())
    if (l->Linked_object()->UhdmType() == T::uhdmcont_assign &&
        textOf(l->Source_node()).find("tmp") != std::string_view::npos)
      target = l->Source_node();
  ASSERT_NE(target, nullptr);
  const std::vector<Splice> edits{deleteLines(c, target)};
  const Sources edited = applySplices(c, edits);
  std::string expected = kCrlf;
  expected.erase(expected.find("  assign tmp"),
                 std::string_view("  assign tmp = din + 4'd1;\r\n").size());
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  // The design is the old one without that assignment.
  auto isTarget = [](std::string_view head, std::string_view block) {
    return head.find("\\_cont_assign:") != std::string_view::npos &&
           block.find("|vpiName:tmp") != std::string_view::npos;
  };
  EXPECT_TRUE(sameDesign(after->designDump(false),
                         removeBlocks(c.designDump(false), isTarget)));
}

TEST(SourceTransform, SvDeleteProcess) {
  Compiled c({{"t.sv", kCrlf}}, {"-elabuhdm"});
  checkInvariants(c);
  // The always_ff, written after a tab and followed by blanks.
  const source_node* target = nullptr;
  for (const source_link* l : c.links())
    if (l->Linked_object()->UhdmType() == T::uhdmalways &&
        textOf(l->Source_node()).substr(0, 9) == "always_ff")
      target = l->Source_node();
  ASSERT_NE(target, nullptr);
  const std::vector<Splice> edits{deleteLines(c, target)};
  const Sources edited = applySplices(c, edits);
  std::string expected = kCrlf;
  expected.erase(
      expected.find("\t always_ff"),
      std::string_view("\t always_ff @(posedge clk) q <= tmp;   \r\n").size());
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  auto isTarget = [](std::string_view head, std::string_view block) {
    return head.find("\\_always:") != std::string_view::npos &&
           block.find("vpiAlwaysType:3") != std::string_view::npos;
  };
  EXPECT_TRUE(sameDesign(after->designDump(false),
                         removeBlocks(c.designDump(false), isTarget)));
}

TEST(SourceTransform, SvInsertDeclaration) {
  Compiled c({{"t.sv", kCrlf}}, {"-elabuhdm"});
  checkInvariants(c);
  // After the last declaration of the module's declarative items.
  const source_link* top = definitionLink(c, "work@top");
  ASSERT_NE(top, nullptr);
  const source_node* last = nullptr;
  for (const source_node* k : children(top->Source_node()))
    if (k->VpiSourceKind() == vpiSrcSvNetDecl ||
        k->VpiSourceKind() == vpiSrcSvVarDecl ||
        k->VpiSourceKind() == vpiSrcSvParamDecl ||
        k->VpiSourceKind() == vpiSrcSvTypedef)
      last = k;
  ASSERT_NE(last, nullptr);
  EXPECT_EQ(textOf(last), "logic [3:0] tmp, keep;");
  const std::vector<Splice> edits{
      insertLineAfter(c, last, "logic [7:0] added_sig;")};
  const Sources edited = applySplices(c, edits);
  std::string expected = kCrlf;
  const size_t at = expected.find("  assign tmp");
  expected.insert(at, "  logic [7:0] added_sig;\r\n");
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_NE(linkTo(*after, T::uhdmlogic_net, "added_sig", vpiOriginExact),
            nullptr);
  const auto isNew = ownedBy("added_sig");
  EXPECT_TRUE(sameDesign(removeBlocks(after->designDump(false), isNew),
                         c.designDump(false)));
}

const char* const kVhdlHier =
    "entity Leaf is generic (N : natural := 1);\n"
    "  port (A : in bit; Y : out bit); end entity Leaf;\n"
    "architecture R of Leaf is begin Y <= not A; end;\n"
    "entity Top is port (I, Clk : in bit; O1, O2, O3 : out bit); end;\n"
    "architecture S of Top is\n"
    "  signal Count : bit;\n"
    "  signal Other : bit;\n"
    "  signal S_Up : bit_vector(0 to 3);\n"
    "  signal S_Dn : bit_vector(7 downto 4);\n"
    "begin\n"
    "  P_Reg : process (Clk) begin\n"
    "    if Clk = '1' then COUNT <= I; end if;\n"
    "  end process P_Reg;\n"
    "  P_Other : process (I) begin\n"
    "    Other <= not I;\n"
    "  end process P_Other;\n"
    "  O3 <= count xor Other;\n"
    "  U_One : entity work.Leaf generic map (N => 2) port map (A => Count, Y "
    "=> O1);\n"
    "  U_Two : entity work.Leaf port map (I, O2);\n"
    "end;\n";

std::vector<std::string> vhdlArgs() { return {"-elabuhdm", "-top", "Top"}; }

TEST(SourceTransform, VhdlRenameSignalEverywhere) {
  Compiled c({{"t.vhd", kVhdlHier}}, vhdlArgs());
  checkInvariants(c);
  const auto decls = objectsNamed(c, {T::uhdmlogic_net}, "count");
  ASSERT_FALSE(decls.empty());
  const auto nodes = renameNodes(c, decls);
  const auto edits = splicesFor(c, nodes, "Tally");
  // Every spelling, whatever its case.
  EXPECT_EQ(startsOf(edits, "t.vhd"), wordOffsets(kVhdlHier, "count", true));
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_TRUE(sameDesign(after->designDump(),
                         replaceWord(c.designDump(), "count", "tally")));
}

TEST(SourceTransform, VhdlRenameEntityAndInstances) {
  Compiled c({{"t.vhd", kVhdlHier}}, vhdlArgs());
  checkInvariants(c);
  std::vector<const source_node*> nodes;
  const source_link* def = definitionLink(c, "work@leaf");
  ASSERT_NE(def, nullptr);
  const source_node* entity = def->Source_node();
  ASSERT_EQ(entity->VpiSourceKind(), vpiSrcVhdlEntity);
  // The entity's name and its end label.
  for (const source_node* n : identifiersIn(entity, "Leaf", true))
    nodes.push_back(n);
  EXPECT_EQ(nodes.size(), 2u);
  // Its architectures name it.
  const source_file* f = entity->Source_file();
  for (const source_node* a : findNodes(f, vpiSrcVhdlArchitecture, "R"))
    for (const source_node* n : identifiersIn(a, "Leaf", true))
      nodes.push_back(n);
  // Each instance names it after its library.
  for (const source_link* l : c.links()) {
    const UHDM::any* o = l->Linked_object();
    if (o->UhdmType() != T::uhdmmodule_inst ||
        l->VpiOriginKind() != vpiOriginShared ||
        static_cast<const UHDM::module_inst*>(o)->VpiDefName() != "work@leaf")
      continue;
    const auto names = identifiersIn(l->Source_node(), "Leaf", true);
    ASSERT_EQ(names.size(), 1u);
    nodes.push_back(names[0]);
  }
  const auto edits = splicesFor(c, nodes, "Unit_X");
  EXPECT_EQ(startsOf(edits, "t.vhd"), wordOffsets(kVhdlHier, "leaf", true));
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_TRUE(sameDesign(after->designDump(),
                         replaceWord(c.designDump(), "leaf", "unit_x")));
}

TEST(SourceTransform, VhdlRenamePortAcrossHierarchy) {
  Compiled c({{"t.vhd", kVhdlHier}}, vhdlArgs());
  checkInvariants(c);
  std::set<const UHDM::any*> decls;
  for (const UHDM::any* o :
       objectsNamed(c, {T::uhdmport, T::uhdmlogic_net}, "a"))
    if (declaringDefinition(o) == "work@leaf") decls.insert(o);
  std::vector<Splice> edits;
  for (const source_node* n : renameNodes(c, decls))
    edits.push_back(spliceAt(c, n, "Din"));
  // The formal of each named association of an instance of Leaf.
  for (const source_link* l : c.links()) {
    const UHDM::any* o = l->Linked_object();
    if (o->UhdmType() != T::uhdmmodule_inst ||
        l->VpiOriginKind() != vpiOriginShared ||
        static_cast<const UHDM::module_inst*>(o)->VpiDefName() != "work@leaf")
      continue;
    for (const source_node* map : children(l->Source_node(), vpiSrcVhdlPortMap))
      for (const source_node* assoc : children(map, vpiSrcVhdlNamedAssoc))
        if (lower(assoc->VpiName()) == "a")
          for (const source_node* formal : children(assoc, vpiSrcFormal))
            for (const source_node* n : identifiersIn(formal, "a", true))
              edits.push_back(spliceAt(c, n, "Din"));
  }
  const Sources edited = applySplices(c, edits);
  std::string expected = kVhdlHier;
  for (auto [from, to] : {std::pair{"port (A : in bit;", "port (Din : in bit;"},
                          std::pair{"not A;", "not Din;"},
                          std::pair{"(A => Count", "(Din => Count"}})
    expected.replace(expected.find(from), std::string_view(from).size(), to);
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  auto before = portConnections(c);
  for (auto& [path, ports] : before)
    for (std::string& p : ports)
      if (p.rfind("a=", 0) == 0) p = "din" + p.substr(1);
  EXPECT_EQ(portConnections(*after), before);
}

TEST(SourceTransform, VhdlGenericAtOneInstance) {
  Compiled c({{"t.vhd", kVhdlHier}}, vhdlArgs());
  checkInvariants(c);
  const source_link* one =
      linkTo(c, T::uhdmmodule_inst, "u_one", vpiOriginShared, "work@top.u_one");
  ASSERT_NE(one, nullptr);
  const auto maps = children(one->Source_node(), vpiSrcVhdlGenericMap);
  ASSERT_EQ(maps.size(), 1u);
  const auto assoc = children(maps[0], vpiSrcVhdlNamedAssoc);
  ASSERT_EQ(assoc.size(), 1u);
  const auto actual = children(assoc[0], vpiSrcActual);
  ASSERT_EQ(actual.size(), 1u);
  ASSERT_EQ(textOf(actual[0]), "2");
  const std::vector<Splice> edits{spliceAt(c, actual[0], "5")};
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  const auto old = instanceBlocks(c.designDump());
  const auto now = instanceBlocks(after->designDump());
  std::set<std::string> changed;
  for (const auto& [path, block] : old)
    if (!now.count(path) || now.at(path) != block) changed.insert(path);
  EXPECT_EQ(changed, (std::set<std::string>{"work@top.u_one"}));
  EXPECT_EQ(instanceParam(c, "work@top.u_one", "n"), "UINT:2");
  EXPECT_EQ(instanceParam(*after, "work@top.u_one", "n"), "UINT:5");
}

TEST(SourceTransform, VhdlAddPortAndAssociations) {
  Compiled c({{"t.vhd", kVhdlHier}}, vhdlArgs());
  checkInvariants(c);
  std::vector<Splice> edits;
  const source_link* def = definitionLink(c, "work@leaf");
  ASSERT_NE(def, nullptr);
  const auto ports = children(def->Source_node(), vpiSrcVhdlPortDecl);
  ASSERT_EQ(ports.size(), 2u);
  edits.push_back({"t.vhd", ports.back()->VpiEndOffset(),
                   ports.back()->VpiEndOffset(), "; En : in bit"});
  for (const source_link* l : c.links()) {
    const UHDM::any* o = l->Linked_object();
    if (o->UhdmType() != T::uhdmmodule_inst ||
        l->VpiOriginKind() != vpiOriginShared ||
        static_cast<const UHDM::module_inst*>(o)->VpiDefName() != "work@leaf")
      continue;
    const auto maps = children(l->Source_node(), vpiSrcVhdlPortMap);
    ASSERT_EQ(maps.size(), 1u);
    const auto assoc = children(maps[0]);
    ASSERT_FALSE(assoc.empty());
    const bool named = assoc.back()->VpiSourceKind() == vpiSrcVhdlNamedAssoc;
    edits.push_back({"t.vhd", assoc.back()->VpiEndOffset(),
                     assoc.back()->VpiEndOffset(),
                     named ? ", En => '1'" : ", '1'"});
  }
  const Sources edited = applySplices(c, edits);
  std::string expected = kVhdlHier;
  for (auto [from, to] :
       {std::pair{"Y : out bit);", "Y : out bit; En : in bit);"},
        std::pair{"Y => O1);", "Y => O1, En => '1');"},
        std::pair{"(I, O2);", "(I, O2, '1');"}})
    expected.replace(expected.find(from), std::string_view(from).size(), to);
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  auto before = portConnections(c);
  for (auto& [path, ports] : before) ports.push_back("en='1'");
  auto now = portConnections(*after);
  ASSERT_EQ(now.size(), before.size());
  for (auto& [path, ports] : now) {
    ASSERT_EQ(ports.size(), before[path].size()) << path;
    EXPECT_EQ(ports.back().substr(0, 3), "en=") << path;
    ports.back() = "en='1'";
  }
  EXPECT_EQ(now, before);
}

TEST(SourceTransform, VhdlDeleteProcess) {
  Compiled c({{"t.vhd", kVhdlHier}}, vhdlArgs());
  checkInvariants(c);
  const source_node* target = nullptr;
  for (const source_link* l : c.links())
    if (l->Linked_object()->UhdmType() == T::uhdmalways &&
        l->Source_node()->VpiName() == "P_Other")
      target = l->Source_node();
  ASSERT_NE(target, nullptr);
  const std::vector<Splice> edits{deleteLines(c, target)};
  const Sources edited = applySplices(c, edits);
  std::string expected = kVhdlHier;
  const size_t from = expected.find("  P_Other");
  const size_t to = expected.find("  O3 <=");
  expected.erase(from, to - from);
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  auto isTarget = [](std::string_view head, std::string_view block) {
    return head.find("\\_always:") != std::string_view::npos &&
           block.find("(work@top.i)") != std::string_view::npos &&
           block.find("(work@top.clk)") == std::string_view::npos;
  };
  EXPECT_TRUE(sameDesign(after->designDump(false),
                         removeBlocks(c.designDump(false), isTarget)));
}

TEST(SourceTransform, VhdlInsertDeclaration) {
  Compiled c({{"t.vhd", kVhdlHier}}, vhdlArgs());
  checkInvariants(c);
  const source_node* arch =
      findNode(c.file("t.vhd"), vpiSrcVhdlArchitecture, "S");
  ASSERT_NE(arch, nullptr);
  const source_node* last = nullptr;
  for (const source_node* k : children(arch))
    if (k->VpiSourceKind() == vpiSrcVhdlSignalDecl ||
        k->VpiSourceKind() == vpiSrcVhdlConstantDecl ||
        k->VpiSourceKind() == vpiSrcVhdlTypeDecl ||
        k->VpiSourceKind() == vpiSrcVhdlSubprogram)
      last = k;
  ASSERT_NE(last, nullptr);
  EXPECT_EQ(textOf(last), "signal S_Dn : bit_vector(7 downto 4);");
  const std::vector<Splice> edits{
      insertLineAfter(c, last, "signal Added_Sig : bit;")};
  const Sources edited = applySplices(c, edits);
  std::string expected = kVhdlHier;
  expected.insert(expected.find("begin\n  P_Reg"),
                  "  signal Added_Sig : bit;\n");
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_NE(linkTo(*after, T::uhdmlogic_net, "added_sig", vpiOriginExact),
            nullptr);
  const auto isNew = ownedBy("added_sig");
  EXPECT_TRUE(sameDesign(removeBlocks(after->designDump(false), isNew),
                         c.designDump(false)));
}

TEST(SourceTransform, VhdlRangeDirection) {
  Compiled c({{"t.vhd", kVhdlHier}}, vhdlArgs());
  checkInvariants(c);
  // Each range of the two signals, from its link: flip its direction.
  std::vector<Splice> edits;
  std::set<const source_node*> done;
  for (const source_link* l : c.links()) {
    if (l->Linked_object()->UhdmType() != T::uhdmrange ||
        l->VpiOriginKind() != vpiOriginExact)
      continue;
    const auto* r = static_cast<const UHDM::range*>(l->Linked_object());
    const source_node* n = l->Source_node();
    if (!done.insert(n).second) continue;
    // The direction vhpiIsUpP gives is the keyword between the bounds.
    const std::string_view text = textOf(n);
    const std::string_view dir = r->VhpiIsUpP() ? " to " : " downto ";
    const size_t at = text.find(dir);
    ASSERT_NE(at, std::string_view::npos) << text;
    const std::string_view left = text.substr(0, at);
    const std::string_view right = text.substr(at + dir.size());
    const auto* lo = ::any_cast<const UHDM::constant*>(r->Left_expr());
    const auto* hi = ::any_cast<const UHDM::constant*>(r->Right_expr());
    ASSERT_NE(lo, nullptr);
    ASSERT_NE(hi, nullptr);
    EXPECT_EQ(lo->VpiDecompile(), left);
    EXPECT_EQ(hi->VpiDecompile(), right);
    edits.push_back(spliceAt(
        c, n, StrCat(right, r->VhpiIsUpP() ? " downto " : " to ", left)));
  }
  ASSERT_EQ(edits.size(), 2u);
  const Sources edited = applySplices(c, edits);
  std::string expected = kVhdlHier;
  for (auto [from, to] : {std::pair{"(0 to 3)", "(3 downto 0)"},
                          std::pair{"(7 downto 4)", "(4 to 7)"}})
    expected.replace(expected.find(from), std::string_view(from).size(), to);
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  std::map<std::string, bool> up;
  for (const source_link* l : after->links())
    if (l->Linked_object()->UhdmType() == T::uhdmrange &&
        l->VpiOriginKind() == vpiOriginExact)
      up[std::string(textOf(l->Source_node()))] =
          static_cast<const UHDM::range*>(l->Linked_object())->VhpiIsUpP();
  EXPECT_EQ(up, (std::map<std::string, bool>{{"3 downto 0", false},
                                             {"4 to 7", true}}));
}

TEST(SourceTransform, FlipIfdefBranch) {
  const std::string sv =
      "module top;\n"
      "`ifdef FAST\n"
      "  logic fast_sel;\n"
      "`else\n"
      "  logic default_sel;\n"
      "`endif\n"
      "  logic common;\n"
      "endmodule\n";
  Compiled c({{"t.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  const source_file* f = c.file("t.sv");
  ASSERT_NE(f, nullptr);
  // The arm that opens the group, not selected: invert its test.
  const source_region* open = nullptr;
  for (const source_region* r : findRegions(f, vpiSrcCondDirective))
    if (r->VpiName() == "ifdef" && r->VpiPredicate() == "FAST") open = r;
  ASSERT_NE(open, nullptr);
  EXPECT_FALSE(open->VpiSelected());
  const std::vector<Splice> edits{
      {"t.sv", open->VpiStartOffset(), open->VpiEndOffset(), "`ifndef FAST"}};
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  const source_file* g = after->file("t.sv");
  for (const source_region* r : findRegions(g, vpiSrcCondDirective))
    if (r->VpiName() == "ifndef") {
      EXPECT_TRUE(r->VpiSelected());
    }
  EXPECT_TRUE(
      sameDesign(removeBlocks(after->designDump(false), ownedBy("fast_sel")),
                 removeBlocks(c.designDump(false), ownedBy("default_sel"))));
  EXPECT_NE(after->designDump(), c.designDump());
}

TEST(SourceTransform, EditSelectedMacroDefinition) {
  const std::string sv =
      "`ifdef WIDE\n"
      "`define W 8\n"
      "`else\n"
      "`define W 4\n"
      "`endif\n"
      "module top; logic [`W-1:0] v; endmodule\n";
  Compiled c({{"t.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  const source_file* f = c.file("t.sv");
  // The definition the call uses: its value.
  const auto calls = findOccurrences(f, vpiSrcMacroExpansion, "W");
  ASSERT_EQ(calls.size(), 1u);
  const source_region* def = calls[0]->Definition();
  ASSERT_NE(def, nullptr);
  ASSERT_TRUE(def->VpiSelected());
  ASSERT_EQ(textOf(f, def), "`define W 4\n");
  const uint32_t value = def->VpiStartOffset() + 10;
  const std::vector<Splice> edits{{"t.sv", value, value + 1, "6"}};
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  // The design is the one written with that value, and not the old one.
  std::string expected = sv;
  expected.replace(expected.find("`define W 4"), 11, "`define W 6");
  Compiled reference({{"t.sv", expected}}, {"-elabuhdm"});
  EXPECT_TRUE(sameDesign(after->designDump(), reference.designDump()));
  EXPECT_FALSE(sameDesign(after->designDump(), c.designDump()));
}

TEST(SourceTransform, WrapInTranslateOff) {
  const std::string sv =
      "module top;\n"
      "  logic kept;\n"
      "  logic dbg;\n"
      "endmodule\n";
  Compiled c({{"t.sv", sv}}, {"-elabuhdm", "-filterprotected"});
  checkInvariants(c);
  const source_link* l = linkTo(c, T::uhdmlogic_net, "dbg", vpiOriginExact);
  ASSERT_NE(l, nullptr);
  const source_node* decl = parentNode(l->Source_node());
  ASSERT_NE(decl, nullptr);
  ASSERT_EQ(textOf(decl), "logic dbg;");
  const std::vector<Splice> edits{
      {"t.sv", decl->VpiStartOffset(), decl->VpiStartOffset(),
       "// synopsys translate_off\n  "},
      {"t.sv", decl->VpiEndOffset(), decl->VpiEndOffset(),
       "\n  // synopsys translate_on"}};
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  const source_file* g = after->file("t.sv");
  EXPECT_EQ(findRegions(g, vpiSrcFiltered).size(), 1u);
  EXPECT_EQ(textOf(g, findRegions(g, vpiSrcFiltered)[0]), "logic dbg;");
  const auto isDbg = ownedBy("dbg");
  EXPECT_TRUE(sameDesign(after->designDump(false),
                         removeBlocks(c.designDump(false), isDbg)));
}

TEST(SourceTransform, UnwrapTranslateOffVhdl) {
  const std::string vhdl =
      "entity E is port (A : in bit; Y : out bit); end;\n"
      "architecture R of E is\n"
      "  signal Kept : bit;\n"
      "  -- pragma translate_off\n"
      "  signal Dbg : bit;\n"
      "  -- pragma translate_on\n"
      "begin\n"
      "  Kept <= A;\n"
      "  Y <= Kept;\n"
      "end;\n";
  Compiled c({{"e.vhd", vhdl}}, {"-elabuhdm", "-filterprotected"});
  checkInvariants(c);
  const source_file* f = c.file("e.vhd");
  ASSERT_EQ(findRegions(f, vpiSrcFiltered).size(), 1u);
  // The pragmas around the filtered text are directives: delete their
  // lines.
  std::vector<Splice> edits;
  for (const source_region* r : findRegions(f, vpiSrcDirective)) {
    if (r->VpiName() != "translate_off" && r->VpiName() != "translate_on")
      continue;
    const std::string_view b = f->VpiSourceContent();
    uint32_t s = r->VpiStartOffset();
    while (s > 0 && b[s - 1] == ' ') --s;
    uint32_t e = r->VpiEndOffset();
    if (e < b.size() && b[e] == '\n') ++e;
    edits.push_back({"e.vhd", s, e, ""});
  }
  ASSERT_EQ(edits.size(), 2u);
  const Sources edited = applySplices(c, edits);
  std::string expected = vhdl;
  for (std::string_view line :
       {"  -- pragma translate_off\n", "  -- pragma translate_on\n"})
    expected.erase(expected.find(line), line.size());
  EXPECT_EQ(edited[0].bytes, expected);
  auto after = recompile(c, edited);
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_TRUE(findRegions(after->file("e.vhd"), vpiSrcFiltered).empty());
  EXPECT_NE(linkTo(*after, T::uhdmlogic_net, "dbg", vpiOriginExact), nullptr);
  const auto isDbg = ownedBy("dbg");
  EXPECT_TRUE(sameDesign(removeBlocks(after->designDump(false), isDbg),
                         c.designDump(false)));
}

TEST(SourceTransform, EditInIncludedFile) {
  const std::string inc = "logic [1:0] from_inc;\nassign from_inc = 2'd1;\n";
  const std::string sv =
      "module top (output logic [1:0] o);\n"
      "`include \"decls.svh\"\n"
      "  assign o = from_inc;\n"
      "endmodule\n";
  Compiled c({{"decls.svh", inc, false}, {"top.sv", sv}},
             {"-elabuhdm", "+incdir+@DIR@"});
  checkInvariants(c);
  const auto decls =
      objectsNamed(c, {T::uhdmlogic_net, T::uhdmlogic_var}, "from_inc");
  const auto edits = splicesFor(c, renameNodes(c, decls), "from_hdr");
  // The links lead the edit to each file it is written in.
  EXPECT_EQ(startsOf(edits, "decls.svh"), wordOffsets(inc, "from_inc"));
  EXPECT_EQ(startsOf(edits, "top.sv"), wordOffsets(sv, "from_inc"));
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_TRUE(sameDesign(after->designDump(),
                         replaceWord(c.designDump(), "from_inc", "from_hdr")));
}

TEST(SourceTransform, EditInMacroBody) {
  const std::string sv =
      "`define DECL(x) \\\n"
      "  logic [x-1:0] m_``x;\n"
      "module top (output logic [1:0] o);\n"
      "  `DECL(2)\n"
      "  `DECL(3)\n"
      "  assign o = m_2;\n"
      "endmodule\n";
  Compiled c({{"t.sv", sv}}, {"-elabuhdm"});
  checkInvariants(c);
  // The links of the declarations a multi-line macro builds lead to the
  // macro's body: one place for every expansion.
  std::set<const source_node*> bodies;
  for (const source_link* l : c.links()) {
    const std::string_view name = l->Linked_object()->VpiName();
    if ((name == "m_2" || name == "m_3") &&
        l->VpiOriginKind() == vpiOriginMacro)
      bodies.insert(l->Source_node());
  }
  ASSERT_EQ(bodies.size(), 1u);
  const source_node* body = *bodies.begin();
  const size_t at = textOf(body).find("m_``x");
  ASSERT_NE(at, std::string_view::npos);
  const uint32_t s = body->VpiStartOffset() + static_cast<uint32_t>(at);
  std::vector<Splice> edits{{"t.sv", s, s + 1, "w"}};
  // And the reference outside the macro, from its link.
  for (const source_node* n : renameNodes(
           c, objectsNamed(c, {T::uhdmlogic_net, T::uhdmlogic_var}, "m_2")))
    if (n->VpiSourceKind() == vpiSrcReference)
      edits.push_back(spliceAt(c, n, "w_2"));
  ASSERT_EQ(edits.size(), 2u);
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  // Every expansion took the edit.
  EXPECT_TRUE(sameDesign(
      after->designDump(),
      replaceWord(replaceWord(c.designDump(), "m_2", "w_2"), "m_3", "w_3")));
}

TEST(SourceTransform, PreserveUnknownBytes) {
  // A BOM, CRLF, tabs, trailing blanks and comments next to the edit; and a
  // Latin-1 file beside it.
  const std::string bom =
      "\xEF\xBB\xBF// \xE2\x82\xAC header\r\n"
      "module top (input logic i, output logic o);\t\r\n"
      "\tlogic\tsig_x ;  // keep \xC3\xA9\r\n"
      "  assign sig_x = i;   \r\n"
      "\r\n"
      "  assign o = /* sig_x */ sig_x;\r\n"
      "endmodule";
  const std::string latin1 =
      "// \xE9t\xE9\nmodule other (input logic i, output logic o);\n"
      "  logic \t sig_x; /* \xE0 */\n  assign sig_x = ~i; assign o = sig_x;\n"
      "endmodule\n";
  Compiled c({{"a.sv", bom}, {"b.sv", latin1}}, {"-elabuhdm"});
  checkInvariants(c);
  std::set<const UHDM::any*> decls;
  for (const UHDM::any* o :
       objectsNamed(c, {T::uhdmlogic_net, T::uhdmlogic_var}, "sig_x"))
    if (declaringDefinition(o) == "work@top") decls.insert(o);
  const auto edits = splicesFor(c, renameNodes(c, decls), "sig_renamed");
  // Only top's, and not the one in the comment.
  std::vector<uint32_t> code = wordOffsets(bom, "sig_x");
  code.erase(std::remove(code.begin(), code.end(),
                         static_cast<uint32_t>(bom.find("sig_x */"))),
             code.end());
  EXPECT_EQ(startsOf(edits, "a.sv"), code);
  EXPECT_TRUE(startsOf(edits, "b.sv").empty());
  auto after = recompile(c, applySplices(c, edits));
  checkInvariants(*after);
  checkRoundTrip(*after);
  checkBytes(c, *after, edits);
  EXPECT_EQ(after->file("a.sv")->VpiEncoding(), vpiEncodingUtf8Bom);
  EXPECT_EQ(after->file("b.sv")->VpiEncoding(), vpiEncodingLatin1);
  EXPECT_EQ(after->file("b.sv")->VpiSourceContent(), latin1);
}

}  // namespace
}  // namespace srcview
}  // namespace SURELOG
