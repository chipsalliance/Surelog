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

// The source view (-sourceview): the bytes of every file, read back from the
// .uhdm database, are the files' bytes; the records and links say what is
// where.

#include "Surelog/SourceCompile/SourceStore.h"

#include <gtest/gtest.h>
#include <uhdm/uhdm.h>
#include <uhdm/uhdm_vpi_user.h>
#include <uhdm/vpi_uhdm.h>

#include <chrono>
#include <filesystem>
#include <fstream>
#include <memory>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

#include "Surelog/API/Surelog.h"
#include "Surelog/CommandLine/CommandLineParser.h"
#include "Surelog/Common/FileSystem.h"
#include "Surelog/Common/PlatformFileSystem.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/SourceCompile/SymbolTable.h"
#include "Surelog/Utils/StringUtils.h"

namespace SURELOG {

namespace fs = std::filesystem;
using namespace UHDM;  // NOLINT

namespace {

class TestFileSystem : public PlatformFileSystem {
 public:
  explicit TestFileSystem(const fs::path& wd) : PlatformFileSystem(wd) {
    FileSystem::setInstance(this);
  }
};

// Compiles `sources` (name, bytes) with `args`, then reads the .uhdm back.
class Compiled {
 public:
  Compiled(const std::vector<std::pair<std::string, std::string>>& sources,
           const std::vector<std::string>& args) {
    m_dir =
        fs::path(testing::TempDir()) /
        StrCat("SourceStore-",
               testing::UnitTest::GetInstance()->current_test_info()->name(),
               "-",
               std::chrono::steady_clock::now().time_since_epoch().count());
    fs::create_directories(m_dir);
    m_fileSystem = std::make_unique<TestFileSystem>(m_dir);
    m_symbols = std::make_unique<SymbolTable>();
    m_errors = std::make_unique<ErrorContainer>(m_symbols.get());
    m_clp =
        std::make_unique<CommandLineParser>(m_errors.get(), m_symbols.get());
    std::vector<std::string> argv{"surelog",
                                  "-parse",
                                  "-nobuiltin",
                                  "-nostdout",
                                  "-noprecompiledcache",
                                  "-o",
                                  (m_dir / "out").string()};
    for (const std::string& a : args) argv.push_back(a);
    for (const auto& [name, bytes] : sources) {
      std::ofstream(m_dir / name, std::ios::binary)
          .write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
      argv.push_back((m_dir / name).string());
    }
    std::vector<const char*> cargv;
    cargv.reserve(argv.size());
    for (const std::string& a : argv) cargv.push_back(a.c_str());
    EXPECT_TRUE(m_clp->parseCommandLine(cargv.size(), cargv.data()));
    scompiler* compiler = start_compiler(m_clp.get());
    shutdown_compiler(compiler);
    const fs::path uhdm = m_dir / "out" / "slpp_all" / "surelog.uhdm";
    EXPECT_TRUE(fs::exists(uhdm));
    for (vpiHandle h : m_serializer.Restore(uhdm)) {
      m_design = static_cast<const design*>(
          reinterpret_cast<const uhdm_handle*>(h)->object);
    }
  }
  ~Compiled() {
    std::error_code ec;
    fs::remove_all(m_dir, ec);
  }
  const design* get() const { return m_design; }
  const source_view* view() const {
    return m_design ? m_design->Source_view() : nullptr;
  }
  const source_file* file(std::string_view name) const {
    if (view() == nullptr || view()->Source_files() == nullptr) return nullptr;
    for (const source_file* f : *view()->Source_files()) {
      const std::string_view n = f->VpiName();
      if (n.size() >= name.size() && n.substr(n.size() - name.size()) == name)
        return f;
    }
    return nullptr;
  }

 private:
  fs::path m_dir;
  std::unique_ptr<TestFileSystem> m_fileSystem;
  std::unique_ptr<SymbolTable> m_symbols;
  std::unique_ptr<ErrorContainer> m_errors;
  std::unique_ptr<CommandLineParser> m_clp;
  Serializer m_serializer;
  const design* m_design = nullptr;
};

// The nodes of `f` (depth first).
std::vector<const source_node*> nodes(const source_file* f) {
  std::vector<const source_node*> out;
  std::vector<const source_node*> stack;
  if (f->Source_nodes())
    stack.assign(f->Source_nodes()->rbegin(), f->Source_nodes()->rend());
  while (!stack.empty()) {
    const source_node* n = stack.back();
    stack.pop_back();
    out.push_back(n);
    if (n->Source_nodes())
      stack.insert(stack.end(), n->Source_nodes()->rbegin(),
                   n->Source_nodes()->rend());
  }
  return out;
}

std::string_view textOf(const source_file* f, const source_node* n) {
  return f->VpiSourceContent().substr(n->VpiStartOffset(),
                                      n->VpiEndOffset() - n->VpiStartOffset());
}

const source_node* findNode(const source_file* f, int32_t kind,
                            std::string_view name) {
  for (const source_node* n : nodes(f))
    if (n->VpiSourceKind() == kind && n->VpiName() == name) return n;
  return nullptr;
}

// SystemVerilog: CRLF and LF mixed, a byte order mark, tabs, a UTF-8
// comment, no final newline.
const std::string kLeaf =
    "\xEF\xBB\xBF// caf\xC3\xA9\r\n"
    "module leaf #(parameter int W = 4) (input logic clk,\r\n"
    "\t\t\t\t  input logic [W-1:0] d, output logic [W-1:0] q);\n"
    "`ifdef NOT_DEFINED\r\n"
    "  wire unused;\n"
    "`else\n"
    "  always_ff @(posedge clk) q <= d;\n"
    "`endif\n"
    "endmodule";
const std::string kTop =
    "`define W8 8\n"
    "module top (input logic clk, input logic [7:0] a, output logic [7:0] y,\n"
    "            output logic [7:0] z);\n"
    "  leaf #(.W(`W8)) u_named (.clk(clk), .d(a), .q(y));\n"
    "  leaf #(8) u_ordered (clk, a, z);\n"
    "endmodule\n";

}  // namespace

TEST(SourceStore, NoViewWithoutTheOption) {
  Compiled c({{"leaf.sv", kLeaf}, {"top.sv", kTop}}, {"-elabuhdm"});
  ASSERT_NE(c.get(), nullptr);
  EXPECT_EQ(c.view(), nullptr);
}

TEST(SourceStore, SystemVerilogBytesRecordsAndLinks) {
  Compiled c({{"leaf.sv", kLeaf}, {"top.sv", kTop}},
             {"-elabuhdm", "-sourceview"});
  ASSERT_NE(c.view(), nullptr);
  EXPECT_EQ(c.view()->VpiSourceFormatVersion(), SourceStore::kFormatVersion);
  const source_file* leaf = c.file("leaf.sv");
  const source_file* top = c.file("top.sv");
  ASSERT_NE(leaf, nullptr);
  ASSERT_NE(top, nullptr);
  // The bytes, exactly.
  EXPECT_EQ(leaf->VpiSourceContent(), kLeaf);
  EXPECT_EQ(top->VpiSourceContent(), kTop);
  EXPECT_EQ(leaf->VpiEncoding(), vpiEncodingUtf8Bom);
  EXPECT_LT(leaf->VpiFileOrder(), top->VpiFileOrder());

  // Nodes cover their text.
  const source_node* module = findNode(leaf, vpiSrcSvModule, "leaf");
  ASSERT_NE(module, nullptr);
  EXPECT_EQ(textOf(leaf, module).substr(0, 11), "module leaf");
  EXPECT_EQ(textOf(leaf, module).substr(textOf(leaf, module).size() - 9),
            "endmodule");
  const source_node* port = findNode(leaf, vpiSrcSvPortDecl, "d");
  ASSERT_NE(port, nullptr);
  EXPECT_EQ(textOf(leaf, port), "input logic [W-1:0] d");
  const source_node* named = findNode(top, vpiSrcSvInstance, "u_named");
  ASSERT_NE(named, nullptr);
  EXPECT_EQ(textOf(top, named), "u_named (.clk(clk), .d(a), .q(y))");
  const source_node* conn = findNode(top, vpiSrcSvNamedConn, "d");
  ASSERT_NE(conn, nullptr);
  EXPECT_EQ(textOf(top, conn), ".d(a)");
  int ordered = 0;
  for (const source_node* n : nodes(top))
    ordered += n->VpiSourceKind() == vpiSrcSvOrderedConn;
  EXPECT_EQ(ordered, 3);
  for (const source_node* n : nodes(leaf)) {
    if (n->VpiSourceKind() == vpiSrcName) {
      EXPECT_EQ(textOf(leaf, n), n->VpiName());
    }
  }

  // The conditional: the arm not read is inactive text.
  bool inactive = false;
  bool selectedElse = false;
  ASSERT_NE(leaf->Source_regions(), nullptr);
  for (const source_region* r : *leaf->Source_regions()) {
    const std::string_view text = leaf->VpiSourceContent().substr(
        r->VpiStartOffset(), r->VpiEndOffset() - r->VpiStartOffset());
    if (r->VpiSourceKind() == vpiSrcInactive)
      inactive = text.find("wire unused;") != std::string_view::npos;
    if (r->VpiSourceKind() == vpiSrcCondDirective && r->VpiName() == "else")
      selectedElse = r->VpiSelected();
  }
  EXPECT_TRUE(inactive);
  EXPECT_TRUE(selectedElse);

  // The macro expansion and its definition.
  const source_occurrence* expansion = nullptr;
  ASSERT_NE(top->Source_occurrences(), nullptr);
  for (const source_occurrence* o : *top->Source_occurrences())
    if (o->VpiSourceKind() == vpiSrcMacroExpansion) expansion = o;
  ASSERT_NE(expansion, nullptr);
  EXPECT_EQ(expansion->VpiName(), "W8");
  ASSERT_NE(expansion->Definition(), nullptr);
  EXPECT_EQ(expansion->Definition()->VpiName(), "W8");

  // Links: the definition is the design unit, an elaborated instance is
  // its instance text.
  ASSERT_NE(c.view()->Source_links(), nullptr);
  bool designUnit = false;
  bool sharedInstance = false;
  for (const source_link* l : *c.view()->Source_links()) {
    const any* o = l->Linked_object();
    if (o->UhdmType() == uhdmmodule_inst && l->Source_node() == module &&
        l->VpiLinkRole() == vpiRoleDesignUnit &&
        l->VpiOriginKind() == vpiOriginExact)
      designUnit = true;
    if (o->UhdmType() == uhdmmodule_inst &&
        l->VpiOriginKind() == vpiOriginShared &&
        l->VpiInstancePath() == "work@top.u_named" &&
        l->Source_node()->VpiSourceKind() == vpiSrcSvInstance &&
        l->Source_node()->VpiName() == "u_named")
      sharedInstance = true;
  }
  EXPECT_TRUE(designUnit);
  EXPECT_TRUE(sharedInstance);

  // The build settings: the command line at least.
  ASSERT_NE(c.view()->Build_settings(), nullptr);
  bool commandLine = false;
  for (const build_setting* b : *c.view()->Build_settings())
    commandLine |= b->VpiSourceKind() == vpiSrcSettingCommandLine;
  EXPECT_TRUE(commandLine);
}

TEST(SourceStore, VhdlBytesRecordsAndLinks) {
  // Latin-1, a conditional analysis directive, CRLF, no final newline.
  const std::string vhdl =
      "-- \xE9t\xE9\r\n"
      "library ieee;\r\nuse ieee.std_logic_1164.all;\r\n"
      "entity Inv is\r\n  generic (W : natural := 2);\r\n"
      "  port (A : in std_logic_vector(W - 1 downto 0);\r\n"
      "        Y : out std_logic_vector(W - 1 downto 0));\r\n"
      "end entity;\r\n"
      "architecture Rtl of Inv is begin\r\n"
      "`if TOOL_TYPE = \"SIMULATION\" then\r\n"
      "  Y <= A;\r\n"
      "`else\r\n"
      "  Y <= not A;\r\n"
      "`end if\r\n"
      "end architecture;";
  const std::string top =
      "library ieee;\nuse ieee.std_logic_1164.all;\n"
      "entity VTop is port (I : in std_logic_vector(3 downto 0);\n"
      "                     O : out std_logic_vector(3 downto 0)); end;\n"
      "architecture S of VTop is begin\n"
      "  U_Inv : entity work.Inv generic map (W => 4) port map (A => I, Y => "
      "O);\n"
      "end;\n";
  Compiled c({{"inv.vhd", vhdl}, {"vtop.vhd", top}},
             {"-elabuhdm", "-sourceview", "-top", "VTop"});
  ASSERT_NE(c.view(), nullptr);
  const source_file* f = c.file("inv.vhd");
  const source_file* t = c.file("vtop.vhd");
  ASSERT_NE(f, nullptr);
  ASSERT_NE(t, nullptr);
  EXPECT_EQ(f->VpiSourceContent(), vhdl);
  EXPECT_EQ(f->VpiEncoding(), vpiEncodingLatin1);
  EXPECT_EQ(f->VpiLanguage(), vpiVhdlLanguage);
  EXPECT_EQ(f->VhpiLibLogicalNameP(), "work");

  // Names as written (UHDM's are lowercase).
  const source_node* entity = findNode(f, vpiSrcVhdlEntity, "Inv");
  ASSERT_NE(entity, nullptr);
  EXPECT_EQ(textOf(f, entity).substr(0, 13), "entity Inv is");
  const source_node* generic = findNode(f, vpiSrcVhdlGenericDecl, "W");
  ASSERT_NE(generic, nullptr);
  EXPECT_EQ(textOf(f, generic), "W : natural := 2");
  const source_node* range = findNode(f, vpiSrcVhdlRange, "");
  ASSERT_NE(range, nullptr);
  EXPECT_EQ(textOf(f, range), "W - 1 downto 0");
  const source_node* instance = findNode(t, vpiSrcVhdlInstance, "U_Inv");
  ASSERT_NE(instance, nullptr);
  const source_node* assoc = findNode(t, vpiSrcVhdlNamedAssoc, "Y");
  ASSERT_NE(assoc, nullptr);
  EXPECT_EQ(textOf(t, assoc), "Y => O");

  // The conditional analysis: the arm left out is inactive.
  bool inactive = false;
  ASSERT_NE(f->Source_regions(), nullptr);
  for (const source_region* r : *f->Source_regions()) {
    if (r->VpiSourceKind() != vpiSrcInactive) continue;
    inactive = f->VpiSourceContent()
                   .substr(r->VpiStartOffset(),
                           r->VpiEndOffset() - r->VpiStartOffset())
                   .find("Y <= A;") != std::string_view::npos;
  }
  EXPECT_TRUE(inactive);

  // The entity's definition links to its node.
  bool linked = false;
  ASSERT_NE(c.view()->Source_links(), nullptr);
  for (const source_link* l : *c.view()->Source_links())
    linked |= l->Linked_object()->UhdmType() == uhdmmodule_inst &&
              l->Source_node() == entity &&
              l->VpiLinkRole() == vpiRoleDesignUnit;
  EXPECT_TRUE(linked);
}

}  // namespace SURELOG
