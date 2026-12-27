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

// Source information across the compilation flows.  Each test compiles one
// design in a single shot and through another flow -- warm cache, -sepcomp +
// -link, -lowmem, -mt / -mp, -fileunit, a precompiled package or library --
// with the surelog EXECUTABLE (-lowmem and -mp start it again), restores both
// .uhdm files with the UHDM serializer and compares:
//
//  * the design dumps, file names, lines, columns and end positions included;
//  * the source views (uhdm-source-emit --list: files, bytes, nodes,
//    regions, occurrences, settings and links);
//  * every object of the user's files against the file itself: the position
//    is inside the file, and a declaration or a reference spans exactly its
//    name.
//
// A defect a flow still has is pinned to what Surelog does TODAY with the
// issue number next to it: such a test passes until the defect is fixed, then
// fails and must be turned into the plain comparison its comment gives.

#include <gtest/gtest.h>
#include <uhdm/UhdmListener.h>
#include <uhdm/uhdm.h>
#include <uhdm/vpi_uhdm.h>
#include <uhdm/vpi_visitor.h>

#ifndef _WIN32
#include <sys/wait.h>
#endif

#include <algorithm>
#include <atomic>
#include <cctype>
#include <chrono>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <map>
#include <regex>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

namespace {

namespace fs = std::filesystem;

struct File {
  std::string name;
  std::string text;
};

std::string readFile(const fs::path& p) {
  std::ifstream in(p, std::ios::binary);
  std::ostringstream s;
  s << in.rdbuf();
  return s.str();
}

std::string replaceAll(std::string s, std::string_view from,
                       std::string_view to) {
  if (from.empty()) return s;
  for (size_t p = 0; (p = s.find(from, p)) != std::string::npos; p += to.size())
    s.replace(p, from.size(), to);
  return s;
}

std::vector<std::string> lines(const std::string& text) {
  std::vector<std::string> out;
  std::istringstream in(text);
  for (std::string l; std::getline(in, l);) out.push_back(l);
  return out;
}

bool iequals(std::string_view a, std::string_view b) {
  return a.size() == b.size() &&
         std::equal(a.begin(), a.end(), b.begin(), [](char x, char y) {
           return std::tolower(static_cast<unsigned char>(x)) ==
                  std::tolower(static_cast<unsigned char>(y));
         });
}

// The first line where two texts differ, for a readable failure.
::testing::AssertionResult sameText(const std::string& actual,
                                    const std::string& expected) {
  if (actual == expected) return ::testing::AssertionSuccess();
  const auto a = lines(actual);
  const auto e = lines(expected);
  size_t i = 0;
  while (i < a.size() && i < e.size() && a[i] == e[i]) ++i;
  return ::testing::AssertionFailure()
         << "first difference at line " << i + 1
         << "\n  actual:   " << (i < a.size() ? a[i] : "<end>")
         << "\n  expected: " << (i < e.size() ? e[i] : "<end>");
}

// One compilation directory: the sources are written into it and every
// surelog step runs in it, with `-o out`.
class Flow {
 public:
  Flow(std::string_view name, const std::vector<File>& files) {
    static std::atomic<int> counter{0};
    const auto* info = testing::UnitTest::GetInstance()->current_test_info();
    m_dir = fs::path(testing::TempDir()) /
            (std::string("SourceInfoFlows-") + info->name() + "-" +
             std::string(name) + "-" + std::to_string(counter++) + "-" +
             std::to_string(
                 std::chrono::steady_clock::now().time_since_epoch().count()));
    fs::create_directories(m_dir);
    // The canonical spelling: Surelog writes the paths it resolves.
    m_dir = fs::canonical(m_dir);
    for (const File& f : files) {
      const fs::path p = m_dir / f.name;
      fs::create_directories(p.parent_path());
      std::ofstream(p, std::ios::binary) << f.text;
    }
  }
  ~Flow() {
    m_serializer.Purge();
    if (std::getenv("SOURCEINFO_KEEP") != nullptr) return;
    std::error_code ec;
    fs::remove_all(m_dir, ec);
  }
  Flow(const Flow&) = delete;
  Flow& operator=(const Flow&) = delete;

  // Runs one surelog step; returns its exit status (128 + signal when it was
  // killed by one).  The step's output is appended to log().
  int run(const std::string& args) {
    const std::string cmd = "cd \"" + m_dir.string() + "\" && \"" +
                            SURELOG_BINARY + "\" " + args +
                            " -o out >> step.log 2>&1";
    const int rc = std::system(cmd.c_str());
#ifndef _WIN32
    if (WIFSIGNALED(rc)) return 128 + WTERMSIG(rc);
    if (WIFEXITED(rc)) return WEXITSTATUS(rc);
#endif
    return rc;
  }
  std::string log() const { return readFile(m_dir / "step.log"); }

  const fs::path& dir() const { return m_dir; }
  fs::path uhdm() const {
    for (const char* sub : {"slpp_all", "slpp_unit"}) {
      const fs::path p = m_dir / "out" / sub / "surelog.uhdm";
      if (fs::exists(p)) return p;
    }
    return {};
  }

  // Restores the .uhdm; false if there is none.
  bool restore() {
    const fs::path p = uhdm();
    if (p.empty()) return false;
    m_handles = m_serializer.Restore(p.string());
    for (vpiHandle h : m_handles)
      m_design = static_cast<const UHDM::design*>(
          reinterpret_cast<const uhdm_handle*>(h)->object);
    return m_design != nullptr;
  }
  const UHDM::design* design() const { return m_design; }
  const UHDM::source_view* view() const {
    return m_design ? m_design->Source_view() : nullptr;
  }

  // The design as uhdm-dump prints it, positions included, with this
  // directory written <DIR>.  Without the source view: it is compared on its
  // own (view()).
  std::string dump() const {
    std::ostringstream out;
    auto* d = const_cast<UHDM::design*>(m_design);
    UHDM::source_view* v = d ? d->Source_view() : nullptr;
    if (v) d->Source_view(static_cast<UHDM::source_view*>(nullptr));
    UHDM::visit_designs(m_handles, out);
    if (v) d->Source_view(v);
    return replaceAll(out.str(), m_dir.string(), "<DIR>");
  }

  // uhdm-source-emit --list: every record of the view and its text, with
  // this directory written <DIR>.  Empty without a view.
  std::string viewList() const {
    const fs::path out = m_dir / "view.txt";
    const std::string cmd = "\"" + std::string(SURELOG_UHDM_SOURCE_EMIT) +
                            "\" --list \"" + uhdm().string() + "\" > \"" +
                            out.string() + "\" 2>&1";
    if (std::system(cmd.c_str()) != 0) return {};
    return replaceAll(readFile(out), m_dir.string(), "<DIR>");
  }

 private:
  fs::path m_dir;
  UHDM::Serializer m_serializer;
  std::vector<vpiHandle> m_handles;
  const UHDM::design* m_design = nullptr;
};

// ---------------------------------------------------------------------------
// The objects and their positions.

struct Located {
  const UHDM::any* object;
  std::string file;
  int line, column, endLine, endColumn;
};

class Collector : public UHDM::UhdmListener {
 public:
  std::vector<Located> objects;

 protected:
  void enterAny(const UHDM::any* const o) override {
    if (o->VpiLineNo() == 0) return;
    objects.push_back({o, std::string(o->VpiFile()),
                       static_cast<int>(o->VpiLineNo()),
                       static_cast<int>(o->VpiColumnNo()),
                       static_cast<int>(o->VpiEndLineNo()),
                       static_cast<int>(o->VpiEndColumnNo())});
  }
};

std::vector<Located> located(const UHDM::design* d) {
  Collector c;
  // Without the view: its records carry no positions of their own, and its
  // links would be the first visit of the objects they name.
  auto* dd = const_cast<UHDM::design*>(d);
  UHDM::source_view* v = dd->Source_view();
  if (v) dd->Source_view(static_cast<UHDM::source_view*>(nullptr));
  c.listenDesign(d);
  if (v) dd->Source_view(v);
  return c.objects;
}

bool isVhdlFile(std::string_view f) {
  return f.size() > 4 &&
         (iequals(f.substr(f.size() - 4), ".vhd") ||
          (f.size() > 5 && iequals(f.substr(f.size() - 5), ".vhdl")));
}

// The objects that span exactly their name where they are written: a
// declaration's or a reference's name.
bool spansItsName(const UHDM::any* o) {
  switch (o->UhdmType()) {
    case UHDM::UHDM_OBJECT_TYPE::uhdmlogic_net:
    case UHDM::UHDM_OBJECT_TYPE::uhdmlogic_var:
    case UHDM::UHDM_OBJECT_TYPE::uhdmport:
    case UHDM::UHDM_OBJECT_TYPE::uhdmref_obj:
    case UHDM::UHDM_OBJECT_TYPE::uhdmparameter:
    case UHDM::UHDM_OBJECT_TYPE::uhdmenum_const:
      return true;
    default:
      return false;
  }
}

// Every object located in one of the user's files (those directly in `dir`)
// is inside that file; a declaration or a reference spans exactly its name.
// Lines that call a macro are skipped: an object a macro builds is located
// in the expanded text.  Returns how many objects were checked.
size_t checkPositions(const UHDM::design* d, const fs::path& dir) {
  std::map<std::string, std::vector<std::string>> files;
  size_t checked = 0;
  for (const Located& l : located(d)) {
    const fs::path p(l.file);
    if (p.parent_path() != dir) continue;
    auto it = files.find(l.file);
    if (it == files.end()) {
      EXPECT_TRUE(fs::exists(p)) << l.file;
      it = files.emplace(l.file, lines(readFile(p))).first;
    }
    const std::vector<std::string>& text = it->second;
    const std::string what =
        std::string(UHDM::UhdmName(l.object->UhdmType())) + " '" +
        std::string(l.object->VpiName()) + "' at " + p.filename().string() +
        ":" + std::to_string(l.line) + ":" + std::to_string(l.column);
    const int n = static_cast<int>(text.size());
    if (l.line < 1 || l.line > n || l.endLine < l.line || l.endLine > n) {
      ADD_FAILURE() << what << " to " << l.endLine << ":" << l.endColumn
                    << ": outside the file (" << n << " lines)";
      continue;
    }
    const std::string& first = text[l.line - 1];
    if (first.find('`') != std::string::npos &&
        !isVhdlFile(l.file))  // A macro call (VHDL has none).
      continue;
    ++checked;
    EXPECT_GE(l.column, 1) << what;
    EXPECT_LE(l.column, static_cast<int>(first.size()) + 1) << what;
    EXPECT_LE(l.endColumn, static_cast<int>(text[l.endLine - 1].size()) + 1)
        << what;
    if (!spansItsName(l.object) || l.endLine != l.line) continue;
    std::string_view name = l.object->VpiName();
    if (name.empty() || name.find_first_of(".[@:\\") != std::string_view::npos)
      continue;
    const std::string_view written =
        std::string_view(first).substr(l.column - 1, l.endColumn - l.column);
    // An instance's port spans its named connection, `.clk(clk)`; a VHDL
    // function's result variable spans the function's specification.
    if (written.size() > name.size() + 2 && written[0] == '.' &&
        written.substr(1, name.size()) == name &&
        written[name.size() + 1] == '(')
      continue;
    if (l.object->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmlogic_var &&
        isVhdlFile(l.file) && iequals(written.substr(0, 9), "function "))
      continue;
    // A VHDL one spans its association, `clk => s`.
    if (l.object->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmport &&
        isVhdlFile(l.file) && written.size() > name.size() &&
        iequals(written.substr(0, name.size()), name) &&
        written.substr(name.size()).find("=>") != std::string_view::npos)
      continue;
    if (isVhdlFile(l.file)) {
      EXPECT_TRUE(iequals(written, name))
          << what << " spans '" << written << "'";
    } else {
      EXPECT_EQ(written, name) << what;
    }
  }
  return checked;
}

// The objects named `name` (any case), with their positions.
std::vector<Located> named(const UHDM::design* d, std::string_view type,
                           std::string_view name) {
  std::vector<Located> out;
  for (const Located& l : located(d))
    if (UHDM::UhdmName(l.object->UhdmType()) == type &&
        iequals(l.object->VpiName(), name))
      out.push_back(l);
  return out;
}

// The distinct (file name, line, column) of the objects named `name` in the
// user's files (those directly in `dir`).
std::set<std::string> where(const UHDM::design* d, const fs::path& dir,
                            std::string_view type, std::string_view name) {
  std::set<std::string> out;
  for (const Located& l : named(d, type, name))
    if (fs::path(l.file).parent_path() == dir)
      out.insert(fs::path(l.file).filename().string() + ":" +
                 std::to_string(l.line) + ":" + std::to_string(l.column) + "-" +
                 std::to_string(l.endLine) + ":" + std::to_string(l.endColumn));
  return out;
}

size_t count(const std::string& text, std::string_view what) {
  size_t n = 0;
  for (size_t p = 0; (p = text.find(what, p)) != std::string::npos;
       p += what.size())
    ++n;
  return n;
}

// The view's build settings, one line each: kind, name, value, origin,
// with `dir` written <DIR>.
std::set<std::string> settings(const UHDM::source_view* v,
                               const fs::path& dir) {
  std::set<std::string> out;
  if (v == nullptr || v->Build_settings() == nullptr) return out;
  for (const UHDM::build_setting* b : *v->Build_settings())
    out.insert(replaceAll(std::to_string(b->VpiSourceKind()) + " '" +
                              std::string(b->VpiName()) + "' '" +
                              std::string(b->VpiSettingValue()) + "' " +
                              std::string(b->VpiSettingOrigin()),
                          dir.string(), "<DIR>"));
  return out;
}

// Restores a flow that must have succeeded.
#define RESTORED(flow)                             \
  do {                                             \
    ASSERT_TRUE((flow).restore()) << (flow).log(); \
  } while (0)

class SourceInfoFlows : public ::testing::Test {
 protected:
  void SetUp() override {
#ifdef _WIN32
    GTEST_SKIP() << "runs surelog through a POSIX shell";
#endif
  }
};

// ---------------------------------------------------------------------------
// SystemVerilog: a package, a module and a top, a header with an include
// guard and a macro, two instances of one module.

const std::vector<File> kSv = {
    {"defs.svh",
     "`ifndef DEFS_SVH\n"
     "`define DEFS_SVH\n"
     "`define WIDTH 8\n"
     "`define REG(n) logic [`WIDTH-1:0] n\n"
     "`endif\n"},
    {"pkg.sv",
     "`include \"defs.svh\"\n"
     "package p;\n"
     "  parameter int unsigned W = `WIDTH;\n"
     "  typedef struct packed {\n"
     "    logic [W-1:0] data;\n"
     "    logic         valid;\n"
     "  } msg_t;\n"
     "  typedef enum logic [1:0] {Idle, Busy, Done} state_t;\n"
     "  function automatic logic [W-1:0] inc(logic [W-1:0] x);\n"
     "    return x + 1;\n"
     "  endfunction\n"
     "endpackage\n"},
    {"sub.sv",
     "`include \"defs.svh\"\n"
     "module sub #(parameter int N = 2) (\n"
     "    input  logic        clk,\n"
     "    input  p::msg_t     in,\n"
     "    output logic [p::W-1:0] out\n"
     ");\n"
     "  `REG(r);\n"
     "  p::state_t st;\n"
     "  always_ff @(posedge clk)\n"
     "\tif (in.valid) r <= p::inc(in.data);   // tab indented\n"
     "  assign out = r;\n"
     "endmodule\n"},
    {"top.sv",
     "module top (input logic clk, input p::msg_t m,\n"
     "            output logic [7:0] o1, o2);\n"
     "  sub #(.N(3)) u1 (.clk(clk), .in(m), .out(o1));\n"
     "  sub          u2 (clk, m, o2);\n"
     "endmodule\n"},
};

const char* const kSvFiles = "pkg.sv sub.sv top.sv";

// The single-shot reference: no cache, no builtin classes.
void singleShot(Flow& f, const std::string& files,
                const std::string& extra = "") {
  ASSERT_EQ(
      f.run("-parse -elabuhdm -nobuiltin -nocache " + extra + " " + files), 0)
      << f.log();
}

TEST_F(SourceInfoFlows, SvSingleShotPositions) {
  Flow a("single", kSv);
  singleShot(a, kSvFiles);
  RESTORED(a);
  EXPECT_GT(checkPositions(a.design(), a.dir()), 100u);
  // Both sides of the instance: the instance, its connections, the
  // definition it is bound to.
  EXPECT_EQ(where(a.design(), a.dir(), "module_inst", "u1"),
            (std::set<std::string>{"top.sv:3:3-3:49"}));
  EXPECT_EQ(where(a.design(), a.dir(), "port", "clk"),
            (std::set<std::string>{"sub.sv:3:25-3:28", "top.sv:1:25-1:28",
                                   "top.sv:3:20-3:29"}));
  // The declaration, and the override `.N(3)` the definition of top holds.
  EXPECT_EQ(where(a.design(), a.dir(), "parameter", "N"),
            (std::set<std::string>{"sub.sv:2:28-2:29", "top.sv:3:9-3:14"}));
  // The tab counts as one column.
  EXPECT_EQ(
      where(a.design(), a.dir(), "ref_obj", "r"),
      (std::set<std::string>{"sub.sv:10:16-10:17", "sub.sv:11:16-11:17"}));
  // An object from the header: the include records it.
  EXPECT_EQ(count(a.dump(), "|vpiIncludedFile:<DIR>/defs.svh"), 2u);
}

TEST_F(SourceInfoFlows, SvWarmCache) {
  Flow a("single", kSv);
  singleShot(a, kSvFiles);
  RESTORED(a);
  Flow b("cache", kSv);
  // The second run restores every file from the cache of the first.
  const std::string args =
      "-parse -elabuhdm -nobuiltin " + std::string(kSvFiles);
  ASSERT_EQ(b.run(args), 0) << b.log();
  ASSERT_EQ(b.run(args), 0) << b.log();
  RESTORED(b);
  EXPECT_TRUE(sameText(b.dump(), a.dump()));
  checkPositions(b.design(), b.dir());
}

TEST_F(SourceInfoFlows, SvSeparateCompilation) {
  Flow a("single", kSv);
  singleShot(a, kSvFiles);
  RESTORED(a);
  Flow c("sepcomp", kSv);
  ASSERT_EQ(c.run("-init"), 0);
  for (const char* f : {"pkg.sv", "sub.sv", "top.sv"})
    ASSERT_EQ(c.run(std::string("-sepcomp -nobuiltin ") + f), 0) << c.log();
  ASSERT_EQ(c.run("-link -elabuhdm -nobuiltin"), 0) << c.log();
  RESTORED(c);
  // The include records included (#4613).
  EXPECT_TRUE(sameText(c.dump(), a.dump()));
  EXPECT_EQ(count(c.dump(), "|vpiIncludedFile:<DIR>/defs.svh"), 2u);
  checkPositions(c.design(), c.dir());
}

TEST_F(SourceInfoFlows, SvLowMem) {
  Flow a("single", kSv);
  singleShot(a, kSvFiles);
  RESTORED(a);
  Flow c("lowmem", kSv);
  singleShot(c, kSvFiles, "-lowmem");
  RESTORED(c);
  // The include records included (#4613).
  EXPECT_TRUE(sameText(c.dump(), a.dump()));
  EXPECT_EQ(count(c.dump(), "|vpiIncludedFile:<DIR>/defs.svh"), 2u);
}

TEST_F(SourceInfoFlows, SvParallelAndFileUnit) {
  Flow a("single", kSv);
  singleShot(a, kSvFiles);
  RESTORED(a);
  for (const char* option : {"-mt 4", "-mp 2", "-fileunit"}) {
    SCOPED_TRACE(option);
    Flow c(std::string(option).substr(1, 2), kSv);
    singleShot(c, kSvFiles, option);
    RESTORED(c);
    EXPECT_TRUE(sameText(c.dump(), a.dump()));
  }
}

TEST_F(SourceInfoFlows, SvSourceViewParallel) {
  Flow a("single", kSv);
  singleShot(a, kSvFiles, "-sourceview");
  RESTORED(a);
  const std::string view = a.viewList();
  ASSERT_NE(view.find("file <DIR>/sub.sv"), std::string::npos) << view;
  for (const char* option : {"-mt 4", "-mp 2"}) {
    SCOPED_TRACE(option);
    Flow c(std::string(option).substr(1, 2), kSv);
    singleShot(c, kSvFiles, std::string("-sourceview ") + option);
    RESTORED(c);
    EXPECT_TRUE(sameText(c.viewList(), view));
  }
}

// -link -sourceview and -lowmem -sourceview record the SV files: -link
// preprocesses them again, -lowmem in this process.  They recorded none
// (#4615).
TEST_F(SourceInfoFlows, SvSeparateCompilationSourceView) {
  const std::vector<File> files = {{"m.sv",
                                    "module m (input logic a, output logic "
                                    "y);\n  assign y = a;\nendmodule\n"}};
  Flow a("single", files);
  ASSERT_EQ(a.run("-parse -sourceview m.sv"), 0) << a.log();
  RESTORED(a);
  ASSERT_NE(a.view(), nullptr);
  Flow c("sepcomp", files);
  ASSERT_EQ(c.run("-init"), 0);
  ASSERT_EQ(c.run("-sepcomp m.sv"), 0) << c.log();
  ASSERT_EQ(c.run("-link -sourceview"), 0) << c.log();
  RESTORED(c);
  ASSERT_NE(c.view(), nullptr);
  EXPECT_TRUE(sameText(c.viewList(), a.viewList()));
  Flow l("lowmem", files);
  ASSERT_EQ(l.run("-parse -sourceview -lowmem m.sv"), 0) << l.log();
  RESTORED(l);
  ASSERT_NE(l.view(), nullptr);
  EXPECT_TRUE(sameText(l.viewList(), a.viewList()));
}

// -link -sourceview preprocesses each SV file again with the defines and
// include directories of its own -sepcomp step, and lists them as build
// settings of that file: d.sv's step has FAST and inc/, n.sv's has neither.
// Each file's view is that of a single shot with its step's settings.
TEST_F(SourceInfoFlows, SvSeparateCompilationStepSettings) {
  const std::vector<File> files = {
      {"inc/defs.svh", "`define W 4\n"},
      {"d.sv",
       "`include \"defs.svh\"\n"
       "module m (input logic [`W-1:0] a, output logic [`W-1:0] y);\n"
       "`ifdef FAST\n  assign y = a;\n`else\n  assign y = ~a;\n`endif\n"
       "endmodule\n"},
      {"n.sv",
       "module n (input logic a, output logic y);\n"
       "`ifdef FAST\n  assign y = a;\n`else\n  assign y = ~a;\n`endif\n"
       "endmodule\n"}};
  Flow c("sepcomp", files);
  ASSERT_EQ(c.run("-init"), 0);
  ASSERT_EQ(c.run("-sepcomp -DFAST +incdir+inc d.sv"), 0) << c.log();
  ASSERT_EQ(c.run("-sepcomp n.sv"), 0) << c.log();
  ASSERT_EQ(c.run("-link -sourceview"), 0) << c.log();
  RESTORED(c);
  ASSERT_NE(c.view(), nullptr);
  const std::string linked = c.viewList();
  // The view of one file: its lines from `file <name>` to the next file or
  // the links, without its order or its region groups, which count across
  // the files of the view (n.sv's come after d.sv's).
  const auto fileView = [](const std::string& list, const std::string& name) {
    const size_t b = list.find("file <DIR>/" + name);
    if (b == std::string::npos) return std::string();
    const size_t e =
        std::min(list.find("\nfile ", b + 1), list.find("\nlink ", b + 1));
    std::string v =
        list.substr(b, e == std::string::npos ? std::string::npos : e - b);
    const size_t o = v.find(" order ");
    if (o != std::string::npos) v.erase(o, v.find(" library", o) - o);
    return std::regex_replace(v, std::regex(" group [0-9]+"), " group");
  };
  Flow d("d", files);
  ASSERT_EQ(d.run("-parse -sourceview -DFAST +incdir+inc d.sv"), 0) << d.log();
  RESTORED(d);
  Flow n("n", files);
  ASSERT_EQ(n.run("-parse -sourceview n.sv"), 0) << n.log();
  RESTORED(n);
  for (const char* f : {"d.sv", "inc/defs.svh"}) {
    SCOPED_TRACE(f);
    ASSERT_FALSE(fileView(linked, f).empty()) << linked;
    EXPECT_TRUE(sameText(fileView(linked, f), fileView(d.viewList(), f)));
  }
  ASSERT_FALSE(fileView(linked, "n.sv").empty()) << linked;
  EXPECT_TRUE(
      sameText(fileView(linked, "n.sv"), fileView(n.viewList(), "n.sv")));
  // The settings, each on the file of its step.
  std::set<std::string> perFile;
  for (const UHDM::build_setting* b : *c.view()->Build_settings())
    if (b->Source_file() != nullptr &&
        b->VpiSourceKind() != vpiSrcSettingLibrary)
      perFile.insert(
          replaceAll(fs::path(b->Source_file()->VpiName()).filename().string() +
                         " " + std::to_string(b->VpiSourceKind()) + " '" +
                         std::string(b->VpiName()) + "' '" +
                         std::string(b->VpiSettingValue()) + "'",
                     c.dir().string(), "<DIR>"));
  const std::string define = std::to_string(vpiSrcSettingDefine);
  const std::string incdir = std::to_string(vpiSrcSettingIncdir);
  EXPECT_EQ(perFile, (std::set<std::string>{
                         "d.sv " + define + " 'FAST' ''",
                         "d.sv " + incdir + " '' '<DIR>/inc'",
                         "d.sv " + incdir + " '' '<DIR>'",
                         "n.sv " + incdir + " '' '<DIR>'",
                     }));
}

// -nocache (and -sourceview, which implies it) on the link step: the link
// still reads its steps' caches.  It used to delete them and parse the
// steps' preprocessed text with no line records: positions after a
// preprocessor directive were garbage, or it crashed (#4614).
TEST_F(SourceInfoFlows, SvLinkWithoutCache) {
  const std::vector<File> files = {{"top.sv",
                                    "module top (input logic clk,\n"
                                    "            input logic [7:0] a,\n"
                                    "            output logic [7:0] y);\n"
                                    "`ifdef FAST\n"
                                    "  assign y = a;\n"
                                    "`else\n"
                                    "  Leaf #(.N(8)) u_leaf (.Clk(clk),\n"
                                    "                        .D(a), .Q(y));\n"
                                    "`endif\n"
                                    "endmodule\n"}};
  Flow a("single", files);
  ASSERT_EQ(a.run("-parse -nocache top.sv"), 0) << a.log();
  RESTORED(a);
  Flow c("sepcomp", files);
  ASSERT_EQ(c.run("-init"), 0);
  ASSERT_EQ(c.run("-sepcomp top.sv"), 0) << c.log();
  ASSERT_EQ(c.run("-link -nocache"), 0) << c.log();
  RESTORED(c);
  EXPECT_TRUE(sameText(c.dump(), a.dump()));
  EXPECT_GT(checkPositions(c.design(), c.dir()), 10u);
  // Again, now that a -nocache link has run in this directory, and with
  // -sourceview.
  for (const char* link : {"-link -nocache", "-link -sourceview"}) {
    SCOPED_TRACE(link);
    ASSERT_EQ(c.run(link), 0) << c.log();
    RESTORED(c);
    EXPECT_TRUE(sameText(c.dump(), a.dump()));
  }
  // And the crash.
  Flow s("include", {{"inc.svh",
                      "`ifndef DEFS_SVH\n`define DEFS_SVH\n`define WIDTH 8\n"
                      "`define REG(n) logic [`WIDTH-1:0] n\n`endif\n"},
                     {"t.sv",
                      "`include \"inc.svh\"\nmodule sub (output logic out);\n"
                      "  // 1\n  // 2\n  // 3\n  // 4\n  // 5\n  // 6\n  // 7\n"
                      "  assign out = 1;\nendmodule\n"}});
  ASSERT_EQ(s.run("-init"), 0);
  ASSERT_EQ(s.run("-sepcomp t.sv"), 0) << s.log();
  EXPECT_EQ(s.run("-link -nocache"), 0) << s.log();
}

// The elaborated value of an overridden parameter is located at the
// override, `8` (u.sv:2:13-2:14), whether the module is defined or not.  It
// was located at the module's default value, or at column 0 when the module
// is undefined (#4642).
TEST_F(SourceInfoFlows, OverriddenParameterValue) {
  const File top = {"u.sv",
                    "module top (input logic a, output logic y);\n"
                    "  Leaf #(.N(8)) u (.D(a), .Q(y));\n"
                    "endmodule\n"};
  const File leaf = {"leaf.sv",
                     "module Leaf #(parameter int N = 1) (input logic D, "
                     "output logic Q);\n  assign Q = D;\nendmodule\n"};
  const auto values = [](const Flow& f) {
    std::set<std::string> out;
    for (const Located& l : located(f.design()))
      if (const auto* c = dynamic_cast<const UHDM::constant*>(l.object);
          c != nullptr && c->VpiDecompile() == "8")
        out.insert(fs::path(l.file).filename().string() + ":" +
                   std::to_string(l.line) + ":" + std::to_string(l.column) +
                   "-" + std::to_string(l.endLine) + ":" +
                   std::to_string(l.endColumn));
    return out;
  };
  Flow d("defined", {top, leaf});
  ASSERT_EQ(d.run("-parse -nocache -nobuiltin u.sv leaf.sv"), 0) << d.log();
  RESTORED(d);
  EXPECT_EQ(values(d), std::set<std::string>({"u.sv:2:13-2:14"}));
  EXPECT_GT(checkPositions(d.design(), d.dir()), 5u);
  Flow u("undefined", {top});
  ASSERT_EQ(u.run("-parse -nocache -nobuiltin u.sv"), 0) << u.log();
  RESTORED(u);
  EXPECT_EQ(values(u), std::set<std::string>({"u.sv:2:13-2:14"}));
}

// A precompiled package is picked by file NAME, but used only for the very
// files it was built from: the shipped uvm_pkg.sv cache was built from
// build/bin/1800.2-2020.3.1, and compiled from that file it gives the same
// design as the source.  Another copy (Surelog's third_party/UVM, the same
// bytes through another path) is compiled from source: the cache would
// replay the build tree's paths and `__FILE__` values (#4620).
TEST_F(SourceInfoFlows, SvPrecompiledPackage) {
  const fs::path bin = fs::path(SURELOG_BINARY).parent_path();
  const fs::path built = bin / "1800.2-2020.3.1" / "src";
  const fs::path copy = fs::path(SURELOG_SOURCE_DIR) / "third_party" / "UVM" /
                        "1800.2-2020.3.1" / "src";
  if (!fs::exists(bin / "pkg" / "work" / "uvm_pkg.sv.slpa") ||
      !fs::exists(built / "uvm_pkg.sv") || !fs::exists(copy / "uvm_pkg.sv"))
    GTEST_SKIP() << "no precompiled UVM";
  const std::vector<File> files = {
      {"top.sv",
       "import uvm_pkg::*;\n"
       "class my_comp extends uvm_component;\n"
       "  function new(string name, uvm_component parent);\n"
       "    super.new(name, parent);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "endmodule\n"}};
  auto compile = [&](const fs::path& uvm, const std::string& extra) {
    auto f = std::make_unique<Flow>(extra.empty() ? "pre" : "src", files);
    // -nobuiltin: UVM's uses of `process` are errors (exit 4), alike in both.
    f->run("-parse -nobuiltin -nocache " + extra + " +incdir+" + uvm.string() +
           " " + (uvm / "uvm_pkg.sv").string() + " top.sv");
    EXPECT_TRUE(f->restore()) << f->log();
    return f;
  };
  // The cache restores the package without its preprocessor warnings: how
  // a log tells that it was used.
  const std::string warning = "[WRN:PP0113]";
  {
    auto pre = compile(built, "");
    auto src = compile(built, "-noprecompiledcache");
    EXPECT_EQ(count(pre->log(), warning), 0u) << "the cache was not used";
    EXPECT_GT(count(src->log(), warning), 0u);
    EXPECT_TRUE(sameText(pre->dump(), src->dump()));
  }
  auto pre = compile(copy, "");
  auto src = compile(copy, "-noprecompiledcache");
  EXPECT_GT(count(pre->log(), warning), 0u) << "the cache was used";
  const std::string p = pre->dump();
  EXPECT_TRUE(sameText(p, src->dump()));
  EXPECT_EQ(count(p, built.string()), 0u);
}

// The builtin classes are compiled from builtin.sv, written in the compile
// directory: every object names a file that exists, and is where the file
// says.  It was <cwd>/builtin.sv, which did not exist (#4621).
TEST_F(SourceInfoFlows, BuiltinClassesFile) {
  Flow a("single", {{"m.sv", "module m; endmodule\n"}});
  ASSERT_EQ(a.run("-parse -nocache m.sv"), 0) << a.log();
  RESTORED(a);
  std::set<std::string> files;
  for (const Located& l : located(a.design())) files.insert(l.file);
  const fs::path compileDir = a.dir() / "out" / "slpp_all";
  EXPECT_EQ(files.count((compileDir / "builtin.sv").string()), 1u);
  EXPECT_EQ(files.count((a.dir() / "builtin.sv").string()), 0u);
  for (const std::string& f : files) EXPECT_TRUE(fs::exists(f)) << f;
  EXPECT_GT(checkPositions(a.design(), compileDir), 20u);
  EXPECT_EQ(where(a.design(), compileDir, "class_defn", "work@mailbox"),
            std::set<std::string>({"builtin.sv:1:3-27:11"}));
}

// ---------------------------------------------------------------------------
// VHDL: a package, an entity analyzed into library mylib, a top using both
// and ieee.

const std::vector<File> kVhdl = {
    {"pkg.vhd",
     "library ieee;\n"
     "use ieee.std_logic_1164.all;\n"
     "package Util is\n"
     "  constant Width : natural := 8;\n"
     "  type State_T is (Idle, Busy);\n"
     "  function Bump(X : std_logic_vector) return std_logic_vector;\n"
     "end package;\n"
     "package body Util is\n"
     "  function Bump(X : std_logic_vector) return std_logic_vector is\n"
     "  begin\n"
     "    return not X;\n"
     "  end function;\n"
     "end package body;\n"},
    {"leaf.vhd",
     "library ieee;\n"
     "use ieee.std_logic_1164.all;\n"
     "use ieee.numeric_std.all;\n"
     "entity Leaf is\n"
     "  generic (N : natural := 4);\n"
     "  port (Clk : in std_logic;\n"
     "        D   : in std_logic_vector(N - 1 downto 0);\n"
     "        Q   : out std_logic_vector(N - 1 downto 0));\n"
     "end entity;\n"
     "architecture Rtl of Leaf is\n"
     "  signal R : unsigned(N - 1 downto 0);\n"
     "begin\n"
     "  process (Clk) begin\n"
     "\tif rising_edge(Clk) then\n"
     "      R <= unsigned(D) + 1;\n"
     "    end if;\n"
     "  end process;\n"
     "  Q <= std_logic_vector(R);\n"
     "end architecture;\n"},
    {"top.vhd",
     "library ieee;\n"
     "use ieee.std_logic_1164.all;\n"
     "library mylib;\n"
     "use work.Util.all;\n"
     "entity Top is\n"
     "  port (Clk : in std_logic;\n"
     "        A   : in std_logic_vector(Width - 1 downto 0);\n"
     "        Y   : out std_logic_vector(Width - 1 downto 0));\n"
     "end entity;\n"
     "architecture Rtl of Top is\n"
     "  signal S : std_logic_vector(Width - 1 downto 0);\n"
     "begin\n"
     "  U1 : entity mylib.Leaf\n"
     "    generic map (N => Width)\n"
     "    port map (Clk => Clk, D => A, Q => S);\n"
     "  Y <= Bump(S);\n"
     "end architecture;\n"},
};

TEST_F(SourceInfoFlows, VhdlSeparateCompilation) {
  Flow a("single", kVhdl);
  ASSERT_EQ(a.run("-parse -elabuhdm -nocache pkg.vhd --work=mylib leaf.vhd "
                  "--work=work top.vhd -top Top"),
            0)
      << a.log();
  RESTORED(a);
  EXPECT_GT(checkPositions(a.design(), a.dir()), 50u);
  // The instance, its port map, and the definition in the other library.
  // The instance starts at its label, its name (#4627).
  EXPECT_EQ(where(a.design(), a.dir(), "module_inst", "u1"),
            (std::set<std::string>{"top.vhd:13:3-15:43"}));
  EXPECT_EQ(
      where(a.design(), a.dir(), "ref_obj", "s"),
      (std::set<std::string>{"top.vhd:15:40-15:41", "top.vhd:16:13-16:14"}));
  EXPECT_EQ(where(a.design(), a.dir(), "logic_net", "r"),
            (std::set<std::string>{"leaf.vhd:11:10-11:11"}));
  // The tab is one column.
  EXPECT_EQ(where(a.design(), a.dir(), "ref_obj", "clk")
                .count("leaf.vhd:14:17-14:20"),
            1u);
  Flow c("sepcomp", kVhdl);
  ASSERT_EQ(c.run("-init"), 0);
  ASSERT_EQ(c.run("-sepcomp pkg.vhd"), 0) << c.log();
  ASSERT_EQ(c.run("-sepcomp --work=mylib leaf.vhd"), 0) << c.log();
  ASSERT_EQ(c.run("-sepcomp top.vhd"), 0) << c.log();
  ASSERT_EQ(c.run("-link -elabuhdm -top Top"), 0) << c.log();
  RESTORED(c);
  EXPECT_TRUE(sameText(c.dump(), a.dump()));
  checkPositions(c.design(), c.dir());
  // The view: re-analyzed by -link, the same records.
  Flow av("singleview", kVhdl);
  ASSERT_EQ(av.run("-parse -elabuhdm -sourceview pkg.vhd --work=mylib "
                   "leaf.vhd --work=work top.vhd -top Top"),
            0)
      << av.log();
  RESTORED(av);
  Flow cv("sepcompview", kVhdl);
  ASSERT_EQ(cv.run("-init"), 0);
  ASSERT_EQ(cv.run("-sepcomp pkg.vhd"), 0) << cv.log();
  ASSERT_EQ(cv.run("-sepcomp --work=mylib leaf.vhd"), 0) << cv.log();
  ASSERT_EQ(cv.run("-sepcomp top.vhd"), 0) << cv.log();
  ASSERT_EQ(cv.run("-link -elabuhdm -sourceview -top Top"), 0) << cv.log();
  RESTORED(cv);
  EXPECT_TRUE(sameText(cv.viewList(), av.viewList()));
}

// A labelled concurrent statement starts at its label: an entity or a
// component instance, whose name the label is, and a process.  They started
// after it (#4627).
TEST_F(SourceInfoFlows, VhdlLabelledStatements) {
  Flow a("single",
         {{"t.vhd",
           "entity c is port (a : in bit; y : out bit); end;\n"
           "architecture r of c is begin y <= a; end;\n"
           "entity t is port (a : in bit; y, z : out bit); end;\n"
           "architecture r of t is\n"
           "  component c is port (a : in bit; y : out bit); end component;\n"
           "begin\n"
           "  U1 : entity work.c port map (a => a, y => y);\n"
           "  U2 : c port map (a => a, y => z);\n"
           "  P1 : process (a) begin end process;\n"
           "end;\n"}});
  ASSERT_EQ(a.run("-parse -nocache -nobuiltin t.vhd -top t"), 0) << a.log();
  RESTORED(a);
  EXPECT_EQ(where(a.design(), a.dir(), "module_inst", "u1"),
            (std::set<std::string>{"t.vhd:7:3-7:48"}));
  EXPECT_EQ(where(a.design(), a.dir(), "module_inst", "u2"),
            (std::set<std::string>{"t.vhd:8:3-8:36"}));
  std::set<std::string> processes;
  for (const Located& l : located(a.design()))
    if (l.object->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmalways)
      processes.insert(std::to_string(l.line) + ":" + std::to_string(l.column) +
                       "-" + std::to_string(l.endLine) + ":" +
                       std::to_string(l.endColumn));
  EXPECT_EQ(processes, (std::set<std::string>{"9:3-9:38"}));
  EXPECT_GT(checkPositions(a.design(), a.dir()), 10u);
}

// The objects restored from ieee.uhdm name its sources, which ship beside it
// in <pkg>/ieee/src under their own names, re-rooted on the precompiled
// directory of the surelog that restores them.  Their lines and columns are
// those of the shipped and of the original sources.  They named the build's
// scratch copies (build/PrecompileIEEE/src, renamed '-' -> '_'), #4619.
TEST_F(SourceInfoFlows, VhdlPrecompiledIeee) {
  Flow a("single", kVhdl);
  ASSERT_EQ(a.run("-parse -elabuhdm -nocache pkg.vhd --work=mylib leaf.vhd "
                  "--work=work top.vhd -top Top"),
            0)
      << a.log();
  RESTORED(a);
  const fs::path ieee = fs::path(SURELOG_SOURCE_DIR) / "third_party" / "IEEE";
  const fs::path shipped =
      fs::path(SURELOG_BINARY).parent_path() / "pkg" / "ieee" / "src";
  std::set<std::string> dirs;
  size_t checked = 0;
  for (const Located& l : located(a.design())) {
    const fs::path p(l.file);
    if (p.parent_path() == a.dir() || p.filename() == "builtin.sv") continue;
    dirs.insert(p.parent_path().string());
    ASSERT_TRUE(fs::exists(p)) << l.file;
    const std::string name = p.filename().string();
    fs::path original = ieee / "ieee" / name;
    if (!fs::exists(original)) original = ieee / "synopsys" / name;
    ASSERT_TRUE(fs::exists(original)) << l.file;
    if (!spansItsName(l.object) || l.line != l.endLine) continue;
    std::string_view n = l.object->VpiName();
    if (n.empty() || n.find_first_of(".[@:\\") != std::string_view::npos)
      continue;
    static std::map<std::string, std::vector<std::string>> cache;
    for (const fs::path& f : {p, original}) {
      auto it = cache.find(f.string());
      if (it == cache.end())
        it = cache.emplace(f.string(), lines(readFile(f))).first;
      ASSERT_LE(l.line, static_cast<int>(it->second.size())) << f;
      const std::string& text = it->second[l.line - 1];
      ASSERT_LE(l.endColumn, static_cast<int>(text.size()) + 1) << f;
      // The span holds the name (a declaration spans more than its name:
      // `alias lv : ... is l;`, `function "and" (...)`).
      std::string span = text.substr(l.column - 1, l.endColumn - l.column);
      std::string lower(n);
      for (char& ch : span) ch = static_cast<char>(std::tolower(ch));
      for (char& ch : lower) ch = static_cast<char>(std::tolower(ch));
      EXPECT_NE(span.find(lower), std::string::npos)
          << f << ":" << l.line << " " << n << " spans '" << span << "'";
    }
    ++checked;
  }
  EXPECT_GT(checked, 100u);
  EXPECT_EQ(dirs, (std::set<std::string>{shipped.string()}));
}

// ---------------------------------------------------------------------------
// VHDL-2019 conditional analysis (LRM 24.2): kept arms keep their original
// positions, removed arms leave no object and shift nothing; nested `if,
// `if around ports, in a declarative region, in a process's declarative and
// statement parts; the standard identifiers and one from -vhdlcond.

const std::vector<File> kCond = {
    {"ca.vhd",
     "library ieee;\n"
     "use ieee.std_logic_1164.all;\n"
     "entity Ca is\n"
     "  port (\n"
     "`if TOOL_TYPE = \"SIMULATION\" then\n"
     "    Dbg : out std_logic;\n"
     "    Dbg2 : out std_logic;\n"
     "`end if\n"
     "    A : in std_logic;\n"
     "    Y : out std_logic);\n"
     "end entity;\n"
     "architecture Rtl of Ca is\n"
     "`if VHDL_VERSION >= \"2008\" then\n"
     "  signal S08 : std_logic;\n"
     "`if TOOL_VENDOR = \"nobody\" then\n"
     "  signal Nested_Dead : std_logic;\n"
     "  signal Nested_Dead2 : std_logic;\n"
     "`elsif TOOL_NAME = \"Surelog\" then\n"
     "  signal Nested_Live : std_logic;\n"
     "`else\n"
     "  signal Nested_Else : std_logic;\n"
     "`end if\n"
     "`else\n"
     "  signal S93 : std_logic;\n"
     "  signal S93b : std_logic;\n"
     "`end if\n"
     "`if MYFLAG = \"on\" then\n"
     "  signal User_On : std_logic;\n"
     "`else\n"
     "  signal User_Off : std_logic;\n"
     "`end if\n"
     "  signal Tail_S : std_logic;\n"
     "begin\n"
     "  process (A)\n"
     "`if TOOL_EDITION = \"\" then\n"
     "    variable V_Ed : std_logic;\n"
     "`else\n"
     "    variable V_Other : std_logic;\n"
     "    variable V_Other2 : std_logic;\n"
     "`end if\n"
     "  begin\n"
     "`if TOOL_VERSION /= \"\" then\n"
     "    V_Ed := A;\n"
     "`else\n"
     "    V_Ed := not A;\n"
     "    V_Ed := '0';\n"
     "`end if\n"
     "`warning \"a warning here\"\n"
     "    Tail_S <= V_Ed;\n"
     "  end process;\n"
     "  S08 <= Tail_S;\n"
     "  Nested_Live <= S08;\n"
     "  User_On <= Nested_Live;\n"
     "  Y <= User_On;\n"
     "end architecture;\n"},
};

void checkConditionalAnalysis(const UHDM::design* d, const fs::path& dir) {
  EXPECT_GT(checkPositions(d, dir), 20u);
  // Nothing from the untaken arms.
  for (const char* dead :
       {"dbg", "dbg2", "nested_dead", "nested_dead2", "nested_else", "s93",
        "s93b", "user_off", "v_other", "v_other2"})
    EXPECT_TRUE(named(d, "logic_net", dead).empty() &&
                named(d, "logic_var", dead).empty() &&
                named(d, "port", dead).empty())
        << dead;
  // What follows a removed arm is where it is written.
  EXPECT_EQ(where(d, dir, "port", "a"),
            (std::set<std::string>{"ca.vhd:9:5-9:6"}));
  EXPECT_EQ(where(d, dir, "logic_net", "nested_live"),
            (std::set<std::string>{"ca.vhd:19:10-19:21"}));
  EXPECT_EQ(where(d, dir, "logic_net", "user_on"),
            (std::set<std::string>{"ca.vhd:28:10-28:17"}));
  EXPECT_EQ(where(d, dir, "logic_net", "tail_s"),
            (std::set<std::string>{"ca.vhd:32:10-32:16"}));
  EXPECT_EQ(where(d, dir, "logic_var", "v_ed"),
            (std::set<std::string>{"ca.vhd:36:14-36:18"}));
  // The kept statement, and the one after the removed arm and the
  // `warning.
  EXPECT_EQ(where(d, dir, "ref_obj", "v_ed"),
            (std::set<std::string>{"ca.vhd:43:5-43:9", "ca.vhd:49:15-49:19"}));
  std::set<int> assignments;
  for (const Located& l : located(d))
    if (l.object->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmassignment &&
        fs::path(l.file).parent_path() == dir)
      assignments.insert(l.line);
  EXPECT_EQ(assignments, (std::set<int>{43, 49}));
}

TEST_F(SourceInfoFlows, VhdlConditionalAnalysis) {
  Flow a("single", kCond);
  ASSERT_EQ(a.run("-parse -elabuhdm -nocache -vhdlcond MYFLAG=on ca.vhd"), 0)
      << a.log();
  RESTORED(a);
  checkConditionalAnalysis(a.design(), a.dir());
  // The `warning's column is 1-based, as every position in the model; it
  // was 0-based, and none printed for the directive at column 1 (#4617).
  const std::string log = a.log();
  EXPECT_NE(log.find("ca.vhd:48:1: `warning directive: a warning here."),
            std::string::npos)
      << log;
}

TEST_F(SourceInfoFlows, VhdlConditionalAnalysisSeparateCompilation) {
  Flow a("single", kCond);
  ASSERT_EQ(a.run("-parse -elabuhdm -nocache -vhdlcond MYFLAG=on ca.vhd"), 0)
      << a.log();
  RESTORED(a);
  Flow c("sepcomp", kCond);
  ASSERT_EQ(c.run("-init"), 0);
  ASSERT_EQ(c.run("-sepcomp -vhdlcond MYFLAG=on ca.vhd"), 0) << c.log();
  ASSERT_EQ(c.run("-link -elabuhdm"), 0) << c.log();
  RESTORED(c);
  EXPECT_TRUE(sameText(c.dump(), a.dump()));
  checkConditionalAnalysis(c.design(), c.dir());
  // The views: the same regions, nodes and links.
  Flow av("singleview", kCond);
  ASSERT_EQ(av.run("-parse -elabuhdm -sourceview -vhdlcond MYFLAG=on ca.vhd"),
            0)
      << av.log();
  RESTORED(av);
  Flow cv("sepcompview", kCond);
  ASSERT_EQ(cv.run("-init"), 0);
  ASSERT_EQ(cv.run("-sepcomp -vhdlcond MYFLAG=on ca.vhd"), 0) << cv.log();
  ASSERT_EQ(cv.run("-link -elabuhdm -sourceview"), 0) << cv.log();
  RESTORED(cv);
  const std::string single = av.viewList();
  ASSERT_NE(single.find("selected 1 predicate 'MYFLAG = \"on\"'"),
            std::string::npos)
      << single;
  EXPECT_TRUE(sameText(cv.viewList(), single));
  // The step's -vhdlcond is a build setting of the linked view, on the file
  // it was analyzed under; it was missing (#4616).
  EXPECT_EQ(
      settings(av.view(), av.dir()).count("602 'myflag' 'on' command line"),
      1u);
  EXPECT_EQ(settings(cv.view(), cv.dir()), settings(av.view(), av.dir()));
  bool onFile = false;
  for (const UHDM::build_setting* b : *cv.view()->Build_settings())
    if (b->VpiSourceKind() == vpiSrcSettingVhdlCond &&
        b->Source_file() != nullptr &&
        fs::path(b->Source_file()->VpiName()).filename() == "ca.vhd")
      onFile = true;
  EXPECT_TRUE(onFile);
}

// An `if around a whole port clause: the kept clause's ports where they are
// written, nothing from the other one; the same through -sepcomp + -link.
TEST_F(SourceInfoFlows, VhdlConditionalPortClause) {
  const std::vector<File> files = {{"p.vhd",
                                    "entity P is\n"
                                    "`if TOOL_TYPE = \"SIMULATION\" then\n"
                                    "  port (A : in bit;\n"
                                    "        B : in bit;\n"
                                    "        Y : out bit);\n"
                                    "`else\n"
                                    "  port (A : in bit;\n"
                                    "        Y : out bit);\n"
                                    "`end if\n"
                                    "end entity;\n"
                                    "architecture Rtl of P is\n"
                                    "begin\n"
                                    "  Y <= A;\n"
                                    "end architecture;\n"}};
  Flow a("single", files);
  ASSERT_EQ(a.run("-parse -elabuhdm -nocache p.vhd"), 0) << a.log();
  RESTORED(a);
  EXPECT_GT(checkPositions(a.design(), a.dir()), 5u);
  EXPECT_EQ(where(a.design(), a.dir(), "port", "a"),
            (std::set<std::string>{"p.vhd:7:9-7:10"}));
  EXPECT_EQ(where(a.design(), a.dir(), "port", "y"),
            (std::set<std::string>{"p.vhd:8:9-8:10"}));
  EXPECT_TRUE(named(a.design(), "port", "b").empty());
  Flow c("sepcomp", files);
  ASSERT_EQ(c.run("-init"), 0);
  ASSERT_EQ(c.run("-sepcomp p.vhd"), 0) << c.log();
  ASSERT_EQ(c.run("-link -elabuhdm"), 0) << c.log();
  RESTORED(c);
  EXPECT_TRUE(sameText(c.dump(), a.dump()));
}

// ---------------------------------------------------------------------------
// Mixed: an SV top (with an `ifdef) instantiating a VHDL entity of library
// vlib (with conditional analysis), and a VHDL top instantiating an SV
// module.

const std::vector<File> kMixedSvTop = {
    {"leaf.vhd",
     "library ieee;\n"
     "use ieee.std_logic_1164.all;\n"
     "entity Leaf is\n"
     "  generic (N : natural := 4);\n"
     "  port (Clk : in std_logic;\n"
     "        D   : in std_logic_vector(N - 1 downto 0);\n"
     "        Q   : out std_logic_vector(N - 1 downto 0));\n"
     "end entity;\n"
     "architecture Rtl of Leaf is\n"
     "`if TOOL_TYPE = \"SIMULATION\" then\n"
     "  signal Sim_Only : std_logic;\n"
     "  signal Sim_Only2 : std_logic;\n"
     "`end if\n"
     "  signal R : std_logic_vector(N - 1 downto 0);\n"
     "begin\n"
     "  process (Clk) begin\n"
     "    if rising_edge(Clk) then\n"
     "      R <= D;\n"
     "    end if;\n"
     "  end process;\n"
     "  Q <= R;\n"
     "end architecture;\n"},
    {"svtop.sv",
     "module svtop (input logic clk,\n"
     "              input logic [7:0] a,\n"
     "              output logic [7:0] y);\n"
     "`ifdef FAST\n"
     "  assign y = a;\n"
     "  assign y = ~a;\n"
     "`else\n"
     "  Leaf #(.N(8)) u_leaf (.Clk(clk),\n"
     "                        .D(a), .Q(y));\n"
     "`endif\n"
     "endmodule\n"},
};

void checkMixedSvTop(const UHDM::design* d, const fs::path& dir) {
  EXPECT_GT(checkPositions(d, dir), 20u);
  // The SV side: the instance, its connections, after the removed arm.
  EXPECT_EQ(where(d, dir, "module_inst", "u_leaf"),
            (std::set<std::string>{"svtop.sv:8:3-9:39"}));
  EXPECT_EQ(where(d, dir, "ref_obj", "a").count("svtop.sv:9:28-9:29"), 1u);
  // The VHDL side: the bound definition, after its removed arm.
  EXPECT_EQ(where(d, dir, "logic_net", "r"),
            (std::set<std::string>{"leaf.vhd:14:10-14:11"}));
  EXPECT_EQ(where(d, dir, "port", "clk").count("leaf.vhd:5:9-5:12"), 1u);
  EXPECT_TRUE(named(d, "logic_net", "sim_only").empty());
  bool bound = false;
  for (const Located& l : named(d, "module_inst", "u_leaf"))
    if (std::string_view(
            static_cast<const UHDM::module_inst*>(l.object)->VpiDefName()) ==
        "vlib@leaf")
      bound = true;
  EXPECT_TRUE(bound);
}

TEST_F(SourceInfoFlows, MixedSvTopVhdlLibrary) {
  const std::string single =
      "-parse -elabuhdm --work=vlib leaf.vhd --work=work svtop.sv -L vlib "
      "-top svtop";
  Flow a("single", kMixedSvTop);
  ASSERT_EQ(a.run(single + " -nocache"), 0) << a.log();
  RESTORED(a);
  checkMixedSvTop(a.design(), a.dir());
  Flow c("sepcomp", kMixedSvTop);
  ASSERT_EQ(c.run("-init"), 0);
  ASSERT_EQ(c.run("-sepcomp --work=vlib leaf.vhd"), 0) << c.log();
  ASSERT_EQ(c.run("-sepcomp svtop.sv"), 0) << c.log();
  ASSERT_EQ(c.run("-link -elabuhdm -L vlib -top svtop"), 0) << c.log();
  RESTORED(c);
  EXPECT_TRUE(sameText(c.dump(), a.dump()));
  checkMixedSvTop(c.design(), c.dir());
  // The views: -link -sourceview records the SV top as well as the VHDL
  // leaf; it recorded the VHDL file only (#4615).
  Flow av("singleview", kMixedSvTop);
  ASSERT_EQ(av.run(single + " -sourceview"), 0) << av.log();
  RESTORED(av);
  Flow cv("sepcompview", kMixedSvTop);
  ASSERT_EQ(cv.run("-init"), 0);
  ASSERT_EQ(cv.run("-sepcomp --work=vlib leaf.vhd"), 0) << cv.log();
  ASSERT_EQ(cv.run("-sepcomp svtop.sv"), 0) << cv.log();
  ASSERT_EQ(cv.run("-link -elabuhdm -L vlib -top svtop -sourceview"), 0)
      << cv.log();
  RESTORED(cv);
  const std::string view = av.viewList();
  ASSERT_NE(view.find("file <DIR>/svtop.sv"), std::string::npos) << view;
  // The order of the files is the order of the steps.
  const auto unordered = [](const std::string& v) {
    return std::regex_replace(v, std::regex(" order [0-9]+"), "");
  };
  EXPECT_TRUE(sameText(unordered(cv.viewList()), unordered(view)));
}

const std::vector<File> kMixedVhdlTop = {
    {"sub.sv",
     "module sub #(parameter int W = 4)\n"
     "  (input logic [W-1:0] i, output logic [W-1:0] o);\n"
     "  assign o = ~i;\n"
     "endmodule\n"},
    {"vtop.vhd",
     "library ieee;\n"
     "use ieee.std_logic_1164.all;\n"
     "entity VTop is\n"
     "  port (A : in std_logic_vector(3 downto 0);\n"
     "        Y : out std_logic_vector(3 downto 0));\n"
     "end entity;\n"
     "architecture Rtl of VTop is\n"
     "begin\n"
     "`if TOOL_TYPE = \"SIMULATION\" then\n"
     "  Y <= A;\n"
     "`else\n"
     "  U_Sub : entity work.sub\n"
     "    generic map (W => 4)\n"
     "    port map (i => A,\n"
     "              o => Y);\n"
     "`end if\n"
     "end architecture;\n"},
};

TEST_F(SourceInfoFlows, MixedVhdlTopSvModule) {
  Flow a("single", kMixedVhdlTop);
  ASSERT_EQ(a.run("-parse -elabuhdm -nocache sub.sv vtop.vhd -top VTop"), 0)
      << a.log();
  RESTORED(a);
  EXPECT_GT(checkPositions(a.design(), a.dir()), 10u);
  // The VHDL side, after the removed arm: the instance and its port map.
  // The instance starts at its label, its name (#4627).
  EXPECT_EQ(where(a.design(), a.dir(), "module_inst", "u_sub"),
            (std::set<std::string>{"vtop.vhd:12:3-15:23"}));
  EXPECT_EQ(
      where(a.design(), a.dir(), "ref_obj", "a").count("vtop.vhd:14:20-14:21"),
      1u);
  // The SV side: the bound definition.
  EXPECT_EQ(where(a.design(), a.dir(), "parameter", "w"),
            (std::set<std::string>{"sub.sv:1:28-1:29"}));
  EXPECT_EQ(where(a.design(), a.dir(), "port", "i").count("sub.sv:2:24-2:25"),
            1u);
  // The generated vhdl_sv_bind.sv is preprocessed into the compile
  // directory's lib/work/, relative to that directory, not to the working
  // directory (out/slpp_all/lib/work/out/slpp_all/vhdl_sv_bind.sv).
  const fs::path work = a.dir() / "out" / "slpp_all" / "lib" / "work";
  EXPECT_TRUE(fs::exists(work / "vhdl_sv_bind.sv"));
  EXPECT_FALSE(fs::exists(work / "out"));
  // Separate compilation: -link preprocesses the vhdl_sv_bind.sv it
  // generates, which no step saw.  It looked for that step's output and
  // stopped (#4618).
  Flow c("sepcomp", kMixedVhdlTop);
  ASSERT_EQ(c.run("-init"), 0);
  ASSERT_EQ(c.run("-sepcomp sub.sv"), 0) << c.log();
  ASSERT_EQ(c.run("-sepcomp vtop.vhd"), 0) << c.log();
  ASSERT_EQ(c.run("-link -elabuhdm -top VTop"), 0) << c.log();
  RESTORED(c);
  EXPECT_TRUE(sameText(c.dump(), a.dump()));
  EXPECT_GT(checkPositions(c.design(), c.dir()), 10u);
}

}  // namespace
