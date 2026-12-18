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

// Test helpers for the source view (-sourceview): compile sources with
// Surelog, RESTORE the .uhdm with the UHDM serializer, and query, check,
// round-trip and edit what the source view says.  Header only: every
// SourceView*_test.cpp is its own binary.

#ifndef SURELOG_SOURCEVIEWTESTUTIL_H
#define SURELOG_SOURCEVIEWTESTUTIL_H
#pragma once

#include <gtest/gtest.h>
#include <uhdm/uhdm.h>
#include <uhdm/uhdm_vpi_user.h>
#include <uhdm/vpi_uhdm.h>
#include <uhdm/vpi_visitor.h>

#include <algorithm>
#include <atomic>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <functional>
#include <map>
#include <memory>
#include <regex>
#include <set>
#include <sstream>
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

namespace SURELOG::srcview {

namespace fs = std::filesystem;

constexpr int32_t kLangSv = 0;
constexpr int32_t kLangVhdl = 1;

// One source file: its name (relative, may hold directories), its bytes, and
// whether it is given on the command line (an included file is not).
struct Src {
  std::string name;
  std::string bytes;
  bool onCommandLine = true;
};
using Sources = std::vector<Src>;

class TestFileSystem : public PlatformFileSystem {
 public:
  explicit TestFileSystem(const fs::path& wd) : PlatformFileSystem(wd) {
    FileSystem::setInstance(this);
  }
};

inline std::string readFile(const fs::path& p) {
  std::ifstream in(p, std::ios::binary);
  std::ostringstream s;
  s << in.rdbuf();
  return s.str();
}

inline std::string fnv1a64(std::string_view s) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (const char c : s) {
    h ^= static_cast<unsigned char>(c);
    h *= 0x100000001b3ULL;
  }
  char buf[32];
  std::snprintf(buf, sizeof(buf), "fnv1a64:%016llx",
                static_cast<unsigned long long>(h));
  return buf;
}

// Compiles `sources` with `args` (-parse -nobuiltin -noprecompiledcache
// -sourceview are always given), then reads the .uhdm back from disk.
class Compiled {
 public:
  Compiled(const Sources& sources, const std::vector<std::string>& args,
           bool sourceView = true)
      : m_sources(sources), m_args(args) {
    static std::atomic<int> counter{0};
    m_dir =
        fs::path(testing::TempDir()) /
        StrCat("SourceView-",
               testing::UnitTest::GetInstance()->current_test_info()->name(),
               "-", counter++, "-",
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
    if (sourceView) argv.emplace_back("-sourceview");
    for (const std::string& a : args) {
      // `@DIR@` is the directory the sources are written to.
      std::string s = a;
      for (size_t p; (p = s.find("@DIR@")) != std::string::npos;)
        s.replace(p, 5, m_dir.string());
      argv.push_back(s);
    }
    for (const Src& f : sources) {
      const fs::path p = m_dir / f.name;
      fs::create_directories(p.parent_path());
      std::ofstream(p, std::ios::binary)
          .write(f.bytes.data(), static_cast<std::streamsize>(f.bytes.size()));
      if (f.onCommandLine) argv.push_back(p.string());
    }
    std::vector<const char*> cargv;
    cargv.reserve(argv.size());
    for (const std::string& a : argv) cargv.push_back(a.c_str());
    m_parsed = m_clp->parseCommandLine(cargv.size(), cargv.data());
    scompiler* compiler = start_compiler(m_clp.get());
    shutdown_compiler(compiler);
    m_uhdm = m_dir / "out" / "slpp_all" / "surelog.uhdm";
    if (fs::exists(m_uhdm)) {
      m_handles = m_serializer.Restore(m_uhdm);
      for (vpiHandle h : m_handles) {
        m_design = static_cast<const UHDM::design*>(
            reinterpret_cast<const uhdm_handle*>(h)->object);
      }
    }
  }
  ~Compiled() {
    if (std::getenv("SOURCEVIEW_KEEP") != nullptr) return;
    std::error_code ec;
    fs::remove_all(m_dir, ec);
  }
  Compiled(const Compiled&) = delete;
  Compiled& operator=(const Compiled&) = delete;

  bool ok() const { return m_parsed && m_design != nullptr; }
  const ErrorContainer* errors() const { return m_errors.get(); }
  const fs::path& dir() const { return m_dir; }
  const fs::path& uhdm() const { return m_uhdm; }
  const Sources& sources() const { return m_sources; }
  const std::vector<std::string>& args() const { return m_args; }
  const UHDM::design* design() const { return m_design; }
  const UHDM::source_view* view() const {
    return m_design ? m_design->Source_view() : nullptr;
  }
  std::vector<const UHDM::source_file*> files() const {
    std::vector<const UHDM::source_file*> out;
    if (view() && view()->Source_files())
      out.assign(view()->Source_files()->begin(),
                 view()->Source_files()->end());
    return out;
  }
  // The file whose name ends with `suffix` ('/'-separated, whatever the
  // platform's separator in the name).
  const UHDM::source_file* file(std::string_view suffix) const {
    for (const UHDM::source_file* f : files()) {
      const std::string n =
          fs::path(std::string(f->VpiName())).generic_string();
      if (n.size() >= suffix.size() &&
          std::string_view(n).substr(n.size() - suffix.size()) == suffix)
        return f;
    }
    return nullptr;
  }
  std::vector<const UHDM::source_link*> links() const {
    std::vector<const UHDM::source_link*> out;
    if (view() && view()->Source_links())
      out.assign(view()->Source_links()->begin(),
                 view()->Source_links()->end());
    return out;
  }
  // The source the file named `name` was written from.
  const Src* source(std::string_view name) const {
    for (const Src& s : m_sources)
      if (s.name == name) return &s;
    return nullptr;
  }

  // The design (UHDM text dump) without the source view, locations and the
  // test directory: what must stay identical across an edit that does not
  // touch it.
  //
  // With `weak` false, without the weakly referenced objects (typespecs and
  // the operands of definitions, reached only by reference): those are
  // anonymous, so an edit that removes or adds an object cannot name the
  // ones it owns there.
  std::string designDump(bool weak = true) const {
    std::ostringstream out;
    // Without the view: its links would be the first visit of the objects
    // they name, which then print as one-line references in the design.
    auto* d = const_cast<UHDM::design*>(m_design);
    UHDM::source_view* view = d ? d->Source_view() : nullptr;
    if (view) d->Source_view(static_cast<UHDM::source_view*>(nullptr));
    UHDM::visit_designs(m_handles, out);
    if (view) d->Source_view(view);
    std::string text = out.str();
    std::istringstream in(text);
    std::string result;
    std::string line;
    std::vector<std::string> lines;
    bool inView = false;
    static const std::regex loc(", line:[0-9]+:[0-9]+, endln:[0-9]+:[0-9]+");
    while (std::getline(in, line)) {
      if (line == "|vpiSourceView:") {
        inView = true;
        continue;
      }
      if (inView) {
        // The view is one top-level object; the next top-level line ends it.
        if (line.rfind("\\_source_view", 0) == 0 || line.empty() ||
            line[0] == ' ')
          continue;
        inView = false;
      }
      line = std::regex_replace(line, loc, "");
      for (size_t p; (p = line.find(m_dir.string())) != std::string::npos;)
        line.replace(p, m_dir.string().size(), "<DIR>");
      lines.push_back(std::move(line));
    }
    // The weakly referenced objects (typespecs, mostly) are each listed in
    // full once, and also as a one-line reference wherever the visit order
    // puts one: keep the full listings.
    bool inWeak = false;
    for (size_t i = 0; i < lines.size(); ++i) {
      if (lines[i] == "\\_weaklyReferenced:") {
        if (!weak) break;
        inWeak = true;
      } else if (inWeak && lines[i].rfind("\\_", 0) == 0 &&
                 (i + 1 == lines.size() || lines[i + 1][0] != ' '))
        continue;
      result += lines[i];
      result += '\n';
    }
    return result;
  }

 private:
  Sources m_sources;
  std::vector<std::string> m_args;
  fs::path m_dir;
  fs::path m_uhdm;
  bool m_parsed = false;
  std::unique_ptr<TestFileSystem> m_fileSystem;
  std::unique_ptr<SymbolTable> m_symbols;
  std::unique_ptr<ErrorContainer> m_errors;
  std::unique_ptr<CommandLineParser> m_clp;
  UHDM::Serializer m_serializer;
  std::vector<vpiHandle> m_handles;
  const UHDM::design* m_design = nullptr;
};

// ---------------------------------------------------------------------------
// Queries.

// The nodes of `f` (depth first, in file order).
inline std::vector<const UHDM::source_node*> nodes(const UHDM::source_file* f) {
  std::vector<const UHDM::source_node*> out;
  std::vector<const UHDM::source_node*> stack;
  if (f && f->Source_nodes())
    stack.assign(f->Source_nodes()->rbegin(), f->Source_nodes()->rend());
  while (!stack.empty()) {
    const UHDM::source_node* n = stack.back();
    stack.pop_back();
    out.push_back(n);
    if (n->Source_nodes())
      stack.insert(stack.end(), n->Source_nodes()->rbegin(),
                   n->Source_nodes()->rend());
  }
  return out;
}

inline std::vector<const UHDM::source_region*> regions(
    const UHDM::source_file* f) {
  std::vector<const UHDM::source_region*> out;
  if (f && f->Source_regions())
    out.assign(f->Source_regions()->begin(), f->Source_regions()->end());
  return out;
}

inline std::vector<const UHDM::source_occurrence*> occurrences(
    const UHDM::source_file* f) {
  std::vector<const UHDM::source_occurrence*> out;
  if (f && f->Source_occurrences())
    out.assign(f->Source_occurrences()->begin(),
               f->Source_occurrences()->end());
  return out;
}

template <typename T>
std::string_view textOf(const UHDM::source_file* f, const T* n) {
  const std::string_view bytes = f->VpiSourceContent();
  if (n->VpiEndOffset() > bytes.size() ||
      n->VpiStartOffset() > n->VpiEndOffset())
    return "<out of bounds>";
  return bytes.substr(n->VpiStartOffset(),
                      n->VpiEndOffset() - n->VpiStartOffset());
}

inline std::string_view textOf(const UHDM::source_node* n) {
  return textOf(n->Source_file(), n);
}

inline std::vector<const UHDM::source_node*> findNodes(
    const UHDM::source_file* f, int32_t kind, std::string_view name) {
  std::vector<const UHDM::source_node*> out;
  for (const UHDM::source_node* n : nodes(f))
    if (n->VpiSourceKind() == kind && n->VpiName() == name) out.push_back(n);
  return out;
}

inline const UHDM::source_node* findNode(const UHDM::source_file* f,
                                         int32_t kind, std::string_view name) {
  const auto v = findNodes(f, kind, name);
  return v.empty() ? nullptr : v.front();
}

// The node `n` is nested in; nullptr for a file's top node.
inline const UHDM::source_node* parentNode(const UHDM::source_node* n) {
  const UHDM::any* p = n ? n->VpiParent() : nullptr;
  return p && p->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmsource_node
             ? static_cast<const UHDM::source_node*>(p)
             : nullptr;
}

// The children of `n` of `kind` (all when 0).
inline std::vector<const UHDM::source_node*> children(
    const UHDM::source_node* n, int32_t kind = 0) {
  std::vector<const UHDM::source_node*> out;
  if (n && n->Source_nodes())
    for (const UHDM::source_node* c : *n->Source_nodes())
      if (kind == 0 || c->VpiSourceKind() == kind) out.push_back(c);
  return out;
}

// The assignments of `kind` to `target`: an assignment has no name unless
// labeled, so they are found by their text, which starts with the target.
inline std::vector<const UHDM::source_node*> assignsTo(
    const UHDM::source_file* f, int32_t kind, std::string_view target) {
  std::vector<const UHDM::source_node*> out;
  for (const UHDM::source_node* n : findNodes(f, kind, "")) {
    const std::string_view t = textOf(n);
    if (t.substr(0, target.size()) == target && t.size() > target.size() &&
        (t[target.size()] == ' ' || t[target.size()] == '<'))
      out.push_back(n);
  }
  return out;
}

// The link of a module definition (its VpiDefName, e.g. work@top).
inline const UHDM::source_link* definitionLink(const Compiled& c,
                                               std::string_view defName) {
  for (const UHDM::source_link* l : c.links()) {
    const UHDM::any* o = l->Linked_object();
    if (o->UhdmType() != UHDM::UHDM_OBJECT_TYPE::uhdmmodule_inst) continue;
    const auto* m = static_cast<const UHDM::module_inst*>(o);
    if (m->VpiDefName() == defName && l->VpiOriginKind() == vpiOriginExact)
      return l;
  }
  return nullptr;
}

// The name nodes directly under `n`.
inline std::vector<const UHDM::source_node*> nameNodes(
    const UHDM::source_node* n) {
  std::vector<const UHDM::source_node*> out;
  if (n && n->Source_nodes())
    for (const UHDM::source_node* c : *n->Source_nodes())
      if (c->VpiSourceKind() == vpiSrcName) out.push_back(c);
  return out;
}

inline const UHDM::source_region* findRegion(const UHDM::source_file* f,
                                             int32_t kind,
                                             std::string_view name) {
  for (const UHDM::source_region* r : regions(f))
    if (r->VpiSourceKind() == kind && r->VpiName() == name) return r;
  return nullptr;
}

inline std::vector<const UHDM::source_region*> findRegions(
    const UHDM::source_file* f, int32_t kind) {
  std::vector<const UHDM::source_region*> out;
  for (const UHDM::source_region* r : regions(f))
    if (r->VpiSourceKind() == kind) out.push_back(r);
  return out;
}

inline std::vector<const UHDM::source_occurrence*> findOccurrences(
    const UHDM::source_file* f, int32_t kind, std::string_view name) {
  std::vector<const UHDM::source_occurrence*> out;
  for (const UHDM::source_occurrence* o : occurrences(f))
    if (o->VpiSourceKind() == kind && o->VpiName() == name) out.push_back(o);
  return out;
}

// The links whose object is of `type` (uhdmXXX) and named `name` (VpiName;
// any name when empty).
inline std::vector<const UHDM::source_link*> linksTo(
    const Compiled& c, UHDM::UHDM_OBJECT_TYPE type, std::string_view name) {
  std::vector<const UHDM::source_link*> out;
  for (const UHDM::source_link* l : c.links()) {
    const UHDM::any* o = l->Linked_object();
    if (o == nullptr || o->UhdmType() != type) continue;
    if (!name.empty() && o->VpiName() != name) continue;
    out.push_back(l);
  }
  return out;
}

// The one link of an object of `type` named `name` with `origin` (and
// `instance` path when not empty); nullptr when none.
inline const UHDM::source_link* linkTo(const Compiled& c,
                                       UHDM::UHDM_OBJECT_TYPE type,
                                       std::string_view name, int32_t origin,
                                       std::string_view instance = {}) {
  for (const UHDM::source_link* l : linksTo(c, type, name))
    if (l->VpiOriginKind() == origin &&
        (instance.empty() || l->VpiInstancePath() == instance))
      return l;
  return nullptr;
}

inline std::string_view linkText(const UHDM::source_link* l) {
  return l && l->Source_node() ? textOf(l->Source_node()) : "<no link>";
}

// The links whose node is `n` or one of its name nodes.
inline std::vector<const UHDM::source_link*> linksAt(
    const Compiled& c, const UHDM::source_node* n) {
  std::vector<const UHDM::source_link*> out;
  for (const UHDM::source_link* l : c.links()) {
    const UHDM::source_node* k = l->Source_node();
    if (k == n) out.push_back(l);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Invariants every source view must satisfy.

inline void checkNodeTree(const UHDM::source_file* f,
                          const UHDM::VectorOfsource_node* list, uint32_t lo,
                          uint32_t hi, std::string_view where) {
  if (list == nullptr) return;
  uint32_t prevEnd = lo;
  for (const UHDM::source_node* n : *list) {
    const uint32_t s = n->VpiStartOffset(), e = n->VpiEndOffset();
    EXPECT_LE(s, e) << f->VpiName() << " " << where << " " << n->VpiName();
    EXPECT_LE(lo, s) << f->VpiName() << ": node " << n->VpiSourceKind() << " '"
                     << n->VpiName() << "' starts before its parent " << where;
    EXPECT_LE(e, hi) << f->VpiName() << ": node " << n->VpiSourceKind() << " '"
                     << n->VpiName() << "' ends after its parent " << where;
    EXPECT_LE(prevEnd, s) << f->VpiName() << ": node " << n->VpiSourceKind()
                          << " '" << n->VpiName()
                          << "' overlaps its previous sibling in " << where;
    EXPECT_EQ(n->Source_file(), f) << n->VpiName();
    prevEnd = std::max(prevEnd, e);
    if (n->VpiSourceKind() == vpiSrcName) {
      EXPECT_EQ(textOf(f, n), n->VpiName())
          << f->VpiName() << ": a name node's text is its name";
    }
    checkNodeTree(f, n->Source_nodes(), s, e, n->VpiName());
  }
}

// Bytes == the file on disk; every record within the bytes; nodes nested in
// their parent and disjoint from their siblings; name nodes spell their
// name; every link complete.
inline void checkInvariants(const Compiled& c) {
  ASSERT_TRUE(c.ok());
  ASSERT_NE(c.view(), nullptr);
  ASSERT_FALSE(c.files().empty());
  uint32_t order = 0;
  for (const UHDM::source_file* f : c.files()) {
    SCOPED_TRACE(std::string(f->VpiName()));
    const std::string_view bytes = f->VpiSourceContent();
    ASSERT_TRUE(fs::exists(std::string(f->VpiName())));
    EXPECT_EQ(bytes, readFile(std::string(f->VpiName())));
    EXPECT_EQ(f->VpiContentHash(), fnv1a64(bytes));
    EXPECT_EQ(f->VpiFileOrder(), order++);
    if (!f->VpiSynthetic()) {
      // A file the user wrote is one of the sources.
      bool known = false;
      for (const Src& s : c.sources())
        known |= fs::equivalent(c.dir() / s.name, std::string(f->VpiName()));
      EXPECT_TRUE(known) << "not a source";
    }
    checkNodeTree(f, f->Source_nodes(), 0, static_cast<uint32_t>(bytes.size()),
                  "file");
    for (const UHDM::source_region* r : regions(f)) {
      EXPECT_LE(r->VpiStartOffset(), r->VpiEndOffset()) << r->VpiName();
      EXPECT_LE(r->VpiEndOffset(), bytes.size()) << r->VpiName();
      EXPECT_EQ(r->Source_file(), f) << r->VpiName();
    }
    for (const UHDM::source_occurrence* o : occurrences(f)) {
      EXPECT_LE(o->VpiStartOffset(), o->VpiEndOffset()) << o->VpiName();
      EXPECT_LE(o->VpiEndOffset(), bytes.size()) << o->VpiName();
      EXPECT_EQ(o->Source_file(), f) << o->VpiName();
      if (o->VpiSourceKind() == vpiSrcInclude) {
        EXPECT_NE(o->Target_file(), nullptr) << o->VpiName();
      }
      if (o->VpiSourceKind() == vpiSrcMacroExpansion &&
          o->Definition() != nullptr) {
        EXPECT_EQ(o->Definition()->VpiSourceKind(), vpiSrcMacroDefinition);
        EXPECT_EQ(o->Definition()->VpiName(), o->VpiName());
      }
    }
  }
  for (const UHDM::source_link* l : c.links()) {
    ASSERT_NE(l->Linked_object(), nullptr);
    ASSERT_NE(l->Source_node(), nullptr);
    EXPECT_GE(l->VpiOriginKind(), vpiOriginExact);
    EXPECT_LE(l->VpiOriginKind(), vpiOriginSynthetic);
    EXPECT_GE(l->VpiLinkRole(), vpiRoleDesignUnit);
    EXPECT_LE(l->VpiLinkRole(), vpiRoleExpression);
    // A shared link names its instance; an exact one names none.
    if (l->VpiOriginKind() == vpiOriginShared) {
      EXPECT_FALSE(l->VpiInstancePath().empty());
    }
    if (l->VpiOriginKind() == vpiOriginExact) {
      EXPECT_TRUE(l->VpiInstancePath().empty());
    }
    if (l->VpiOriginKind() == vpiOriginSynthetic) {
      EXPECT_TRUE(l->Source_node()->Source_file()->VpiSynthetic());
    }
  }
}

// ---------------------------------------------------------------------------
// Round trip through uhdm-source-emit.

#ifdef SURELOG_UHDM_SOURCE_EMIT
inline int runEmit(const std::string& args) {
#ifdef _WIN32
  // cmd.exe has no /dev/null, and `cmd /c` drops the first and the last
  // quote of a line that has more than two: quote the whole line once more.
  const std::string cmd =
      StrCat("\"\"", SURELOG_UHDM_SOURCE_EMIT, "\" ", args, " > NUL 2>&1\"");
#else
  const std::string cmd =
      StrCat("\"", SURELOG_UHDM_SOURCE_EMIT, "\" ", args, " > /dev/null 2>&1");
#endif
  const int rc = std::system(cmd.c_str());
  return rc;
}

// `--out` writes every file back byte for byte; `--check` is clean.
inline void checkRoundTrip(const Compiled& c) {
  ASSERT_TRUE(c.ok());
  const fs::path out = c.dir() / "emitted";
  EXPECT_EQ(runEmit(StrCat("--check \"", c.uhdm().string(), "\"")), 0);
  ASSERT_EQ(runEmit(StrCat("--out \"", out.string(), "\" \"", c.uhdm().string(),
                           "\"")),
            0);
  for (const UHDM::source_file* f : c.files()) {
    // DIR/<name without its root>, as uhdm-source-emit writes it: never the
    // source file itself (C:\... on Windows), never outside DIR.
    const fs::path p =
        out /
        fs::path(std::string(f->VpiName())).relative_path().lexically_normal();
    const fs::path rel = p.lexically_normal().lexically_relative(out);
    ASSERT_TRUE(!rel.empty() && *rel.begin() != "..") << p;
    ASSERT_TRUE(fs::exists(p)) << p;
    EXPECT_EQ(readFile(p), f->VpiSourceContent()) << p;
    if (!f->VpiSynthetic()) {
      EXPECT_EQ(readFile(p), readFile(std::string(f->VpiName()))) << p;
    }
  }
}
#endif

// ---------------------------------------------------------------------------
// Edits: splice text into a file at spans the view gave, then recompile.

struct Splice {
  std::string file;  // the Src name
  uint32_t start;
  uint32_t end;
  std::string text;
};

// The Src name of a source file of `c`.
inline std::string srcName(const Compiled& c, const UHDM::source_file* f) {
  for (const Src& s : c.sources())
    if (fs::equivalent(c.dir() / s.name, std::string(f->VpiName())))
      return s.name;
  return {};
}

inline Splice spliceAt(const Compiled& c, const UHDM::source_node* n,
                       std::string text) {
  return {srcName(c, n->Source_file()), n->VpiStartOffset(), n->VpiEndOffset(),
          std::move(text)};
}

// The sources of `c` with `edits` applied (from the end of each file, so
// offsets stay valid).  The bytes are the source view's, which are the
// file's.
inline Sources applySplices(const Compiled& c, std::vector<Splice> edits) {
  Sources out = c.sources();
  std::sort(edits.begin(), edits.end(), [](const Splice& a, const Splice& b) {
    return a.file != b.file ? a.file < b.file : a.start > b.start;
  });
  for (size_t i = 1; i < edits.size(); ++i) {
    if (edits[i].file == edits[i - 1].file) {
      EXPECT_LE(edits[i].end, edits[i - 1].start) << "overlapping edits";
    }
  }
  for (const Splice& e : edits) {
    bool found = false;
    for (Src& s : out) {
      if (s.name != e.file) continue;
      found = true;
      EXPECT_LE(e.end, s.bytes.size());
      s.bytes.replace(e.start, e.end - e.start, e.text);
    }
    EXPECT_TRUE(found) << e.file;
  }
  return out;
}

// The bytes outside the edits are untouched: `after` is `before` with only
// the spliced ranges replaced.
inline void checkOnlySpliced(const std::string& before,
                             const std::string& after,
                             std::vector<Splice> edits) {
  std::sort(edits.begin(), edits.end(),
            [](const Splice& a, const Splice& b) { return a.start < b.start; });
  std::string expected;
  uint32_t pos = 0;
  for (const Splice& e : edits) {
    expected.append(before, pos, e.start - pos);
    expected += e.text;
    pos = e.end;
  }
  expected.append(before, pos, std::string::npos);
  EXPECT_EQ(after, expected);
}

// Replaces the whole word `from` with `to` in `text` (identifier
// boundaries).
inline std::string replaceWord(std::string text, std::string_view from,
                               std::string_view to) {
  auto isId = [](char ch) {
    return std::isalnum(static_cast<unsigned char>(ch)) || ch == '_' ||
           ch == '$';
  };
  std::string out;
  size_t pos = 0;
  while (true) {
    const size_t p = text.find(from, pos);
    if (p == std::string::npos) break;
    const bool left = p == 0 || !isId(text[p - 1]);
    const bool right =
        p + from.size() >= text.size() || !isId(text[p + from.size()]);
    out.append(text, pos, p - pos);
    out += left && right ? std::string(to) : std::string(from);
    pos = p + from.size();
  }
  out.append(text, pos, std::string::npos);
  return out;
}

// Compiles `sources` with the arguments `c` was compiled with.
inline std::unique_ptr<Compiled> recompile(const Compiled& c,
                                           const Sources& sources) {
  return std::make_unique<Compiled>(sources, c.args());
}

// ---------------------------------------------------------------------------
// Comparing designs: the text dump (Compiled::designDump) is a tree of
// blocks, an object's line followed by the more indented lines under it.

inline size_t indentOf(std::string_view line) {
  size_t i = 0;
  while (i < line.size() && line[i] == ' ') ++i;
  return i;
}

inline std::vector<std::string> dumpLines(const std::string& dump) {
  std::vector<std::string> out;
  std::istringstream in(dump);
  for (std::string line; std::getline(in, line);) out.push_back(line);
  return out;
}

// The end (exclusive) of the block that starts at line `i`.
inline size_t blockEnd(const std::vector<std::string>& lines, size_t i) {
  const size_t indent = indentOf(lines[i]);
  size_t j = i + 1;
  while (j < lines.size() && indentOf(lines[j]) > indent) ++j;
  return j;
}

// `dump` without the blocks whose head line `drop` selects (given the head
// line and the whole block's text).
inline std::string removeBlocks(
    const std::string& dump,
    const std::function<bool(std::string_view head, std::string_view block)>&
        drop) {
  const std::vector<std::string> lines = dumpLines(dump);
  std::vector<std::string> out;
  for (size_t i = 0; i < lines.size();) {
    const size_t e = blockEnd(lines, i);
    std::string block;
    for (size_t k = i; k < e; ++k) block += lines[k] + "\n";
    if (lines[i].find("\\_") != std::string::npos && drop(lines[i], block)) {
      // With the `|property:` line that introduces it.
      if (!out.empty() && indentOf(out.back()) == indentOf(lines[i]) &&
          out.back().find('|') == indentOf(out.back()) &&
          out.back().back() == ':')
        out.pop_back();
      i = e;
      continue;
    }
    out.push_back(lines[i]);
    ++i;
  }
  std::string text;
  for (const std::string& l : out) text += l + "\n";
  return text;
}

// The elaborated instances below the tops of `dump`, by full path: each
// one's whole block
// (the largest of its copies), with the blocks of the instances inside it
// reduced to their head line.
inline std::map<std::string, std::string> instanceBlocks(
    const std::string& dump) {
  const std::vector<std::string> lines = dumpLines(dump);
  static const std::regex head(R"(\\_module_inst: \S+ \((work@[^)]*)\))");
  std::map<std::string, std::pair<size_t, size_t>> largest;
  for (size_t i = 0; i < lines.size(); ++i) {
    std::smatch m;
    if (!std::regex_search(lines[i], m, head)) continue;
    const std::string path = m[1];
    // Only instances under a top: a top prints as its definition does.
    if (path.find('.') == std::string::npos) continue;
    const size_t e = blockEnd(lines, i);
    auto it = largest.find(path);
    if (it == largest.end() || e - i > it->second.second - it->second.first)
      largest[path] = {i, e};
  }
  std::map<std::string, std::string> out;
  for (const auto& [path, range] : largest) {
    std::string text = lines[range.first] + "\n";
    for (size_t k = range.first + 1; k < range.second;) {
      std::smatch m;
      if (std::regex_search(lines[k], m, head) && m[1] != path) {
        const size_t e = blockEnd(lines, k);
        text += lines[k] + "\n";
        k = e;
        continue;
      }
      text += lines[k] + "\n";
      ++k;
    }
    out[path] = text;
  }
  return out;
}

// A removeBlocks predicate: the objects whose head names `name`, and the
// objects owned by one (whose parent does), wherever the dump lists them.
inline std::function<bool(std::string_view, std::string_view)> ownedBy(
    std::string name) {
  return [name = std::move(name)](std::string_view head,
                                  std::string_view block) {
    if (head.find(name) != std::string_view::npos) return true;
    const size_t p = block.find("|vpiParent:\n");
    if (p == std::string_view::npos) return false;
    const size_t s = p + 12;
    const std::string_view parent = block.substr(s, block.find('\n', s) - s);
    return parent.find(name) != std::string_view::npos;
  };
}

// `lines[begin, end)` with the runs of items listed by name sorted: an item
// is a `|kind:` line and the block after it at the same indentation; the
// design's own lists (column 0) and the typedefs of a scope are listed by
// name, so a rename reorders them.  The weakly referenced objects, bare
// column-0 blocks, are sorted too.
inline void sortRuns(const std::vector<std::string>& lines, size_t begin,
                     size_t end, std::string& out) {
  auto isBlock = [&](size_t k, size_t indent) {
    return k < end && indentOf(lines[k]) == indent &&
           lines[k].compare(indent, 2, "\\_") == 0 && lines[k].back() != ':';
  };
  auto isItem = [&](size_t k) {
    const size_t indent = indentOf(lines[k]);
    if (lines[k].compare(indent, 1, "|") != 0 || !isBlock(k + 1, indent))
      return false;
    return indent == 0 || lines[k].compare(indent, 12, "|vpiTypedef:") == 0;
  };
  for (size_t i = begin; i < end;) {
    const bool bare = indentOf(lines[i]) == 0 && isBlock(i, 0);
    if (!bare && !isItem(i)) {
      // A plain line, or the head of a block: sort inside it.
      const size_t e = blockEnd(lines, i);
      out += lines[i] + "\n";
      sortRuns(lines, i + 1, std::min(e, end), out);
      i = std::min(e, end);
      continue;
    }
    const size_t indent = indentOf(lines[i]);
    const std::string kind = bare ? std::string() : lines[i];
    std::vector<std::string> items;
    while (i < end && (bare ? isBlock(i, 0) : lines[i] == kind && isItem(i))) {
      const size_t head = bare ? i : i + 1;
      const size_t e = std::min(blockEnd(lines, head), end);
      std::string b;
      if (!bare) b += lines[i] + "\n";
      b += lines[head] + "\n";
      sortRuns(lines, head + 1, e, b);
      items.push_back(std::move(b));
      i = e;
    }
    (void)indent;
    std::sort(items.begin(), items.end());
    for (const std::string& b : items) out += b;
  }
}

inline std::string sortedDump(const std::string& dump) {
  const std::vector<std::string> lines = dumpLines(dump);
  std::string out;
  sortRuns(lines, 0, lines.size(), out);
  return out;
}

// The two dumps are the same design: on a difference, the first differing
// line of each, with a few lines of context.
inline ::testing::AssertionResult sameDesign(const std::string& actual,
                                             const std::string& expected) {
  const std::vector<std::string> a = dumpLines(sortedDump(actual));
  const std::vector<std::string> e = dumpLines(sortedDump(expected));
  if (const char* d = std::getenv("SOURCEVIEW_DUMPS")) {
    // Debugging: both sides, as compared.
    static int n = 0;
    ++n;
    std::ofstream(StrCat(d, "/actual", n, ".txt")) << sortedDump(actual);
    std::ofstream(StrCat(d, "/expected", n, ".txt")) << sortedDump(expected);
  }
  if (a == e) return ::testing::AssertionSuccess();
  size_t i = 0;
  while (i < a.size() && i < e.size() && a[i] == e[i]) ++i;
  auto around = [i](const std::vector<std::string>& v) {
    std::string out;
    for (size_t k = i >= 3 ? i - 3 : 0; k < std::min(v.size(), i + 3); ++k)
      out += StrCat(k == i ? "> " : "  ", v[k], "\n");
    return out;
  };
  return ::testing::AssertionFailure()
         << "designs differ at dump line " << i << " (" << a.size() << " vs "
         << e.size() << " lines)\nactual:\n"
         << around(a) << "expected:\n"
         << around(e);
}

// ---------------------------------------------------------------------------
// Renames, driven by the view alone.

inline bool isVhdl(const UHDM::source_node* n) {
  return n->Source_file()->VpiLanguage() == vpiVhdlLanguage;
}

// A name without its scope (`pkg::name` -> `name`).
inline std::string_view unqualifiedName(std::string_view name) {
  const size_t p = name.rfind("::");
  return p == std::string_view::npos ? name : name.substr(p + 2);
}

// The text of node `n` spells `name` (VHDL: in any case).
inline bool spells(const UHDM::source_node* n, std::string_view name) {
  const std::string_view t = textOf(n);
  if (t.size() != name.size()) return false;
  for (size_t i = 0; i < t.size(); ++i)
    if (t[i] != name[i] &&
        !(isVhdl(n) && std::tolower(static_cast<unsigned char>(t[i])) ==
                           std::tolower(static_cast<unsigned char>(name[i]))))
      return false;
  return true;
}

inline bool isIdentifier(const UHDM::source_node* n) {
  return n->VpiSourceKind() == vpiSrcName ||
         n->VpiSourceKind() == vpiSrcReference;
}

// The identifier node of `n` that spells `name`: `n` itself, else one of its
// direct children (the name of a construct node).
inline const UHDM::source_node* identifierOf(const UHDM::source_node* n,
                                             std::string_view name) {
  if (isIdentifier(n)) return spells(n, name) ? n : nullptr;
  for (const UHDM::source_node* k : children(n))
    if (isIdentifier(k) && spells(k, name)) return k;
  return nullptr;
}

// The definition (VpiDefName) or package name an object is declared in.
inline std::string_view declaringScope(const UHDM::any* o) {
  for (const UHDM::any* p = o->VpiParent(); p != nullptr; p = p->VpiParent()) {
    if (p->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmmodule_inst)
      return static_cast<const UHDM::module_inst*>(p)->VpiDefName();
    if (p->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmpackage)
      return p->VpiName();
  }
  return {};
}

// The object a use refers to: the actual of a reference or select, the
// subprogram of a call, the type of a type reference.
inline const UHDM::any* referent(const UHDM::any* o) {
  if (const auto* r = ::any_cast<const UHDM::ref_obj*>(o))
    return r->Actual_group();
  if (const auto* r = ::any_cast<const UHDM::bit_select*>(o))
    return r->Actual_group();
  if (const auto* r = ::any_cast<const UHDM::part_select*>(o))
    return r->Actual_group();
  if (const auto* r = ::any_cast<const UHDM::indexed_part_select*>(o))
    return r->Actual_group();
  if (const auto* r = ::any_cast<const UHDM::var_select*>(o))
    return r->Actual_group();
  if (const auto* r = ::any_cast<const UHDM::func_call*>(o))
    return r->Function();
  if (const auto* r = ::any_cast<const UHDM::task_call*>(o)) return r->Task();
  if (const auto* r = ::any_cast<const UHDM::ref_typespec*>(o))
    return r->Actual_typespec();
  return nullptr;
}

// The nodes a rename of the objects in `decls` edits, from the links alone:
//  * the identifier of each of their links, and of each link to an object
//    that refers to one of them (a reference, a select, a call, a type
//    reference);
//  * the identifier of a link to a constant or to an UNBOUND reference that
//    spells the name: a reference Surelog folded into a value, or left
//    unresolved in a definition, has no other trace (a parameter in a port
//    range, a generate-for bound);
//  * the identifiers spelling the name inside the node of a range of the
//    declaring scope: VHDL keeps a range's bounds only as values;
//  * the formal of every override of a parameter: the elaborated override
//    carries the declaration's location, so the formal is found from the
//    instance's node (SV `.P(v)`, VHDL `P => v`).
// One node per span.
inline std::vector<const UHDM::source_node*> renameNodes(
    const Compiled& c, const std::set<const UHDM::any*>& decls) {
  std::set<std::string> names;
  std::set<std::string_view> scopes;
  bool parameters = false;
  std::set<std::string> packages;
  for (const UHDM::any* d : decls) {
    if (d->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmpackage)
      packages.emplace(d->VpiName());
    names.emplace(unqualifiedName(d->VpiName()));
    scopes.insert(declaringScope(d));
    parameters |= d->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmparameter;
  }
  std::vector<const UHDM::source_node*> out;
  std::set<std::pair<const UHDM::source_file*, uint32_t>> seen;
  auto add = [&](const UHDM::source_node* n) {
    if (n == nullptr) return;
    for (const std::string& name : names)
      if (const UHDM::source_node* id = identifierOf(n, name))
        if (seen.emplace(id->Source_file(), id->VpiStartOffset()).second)
          out.push_back(id);
  };
  for (const UHDM::source_link* l : c.links()) {
    const UHDM::any* o = l->Linked_object();
    const UHDM::source_node* n = l->Source_node();
    if (decls.count(o)) {
      add(n);
      continue;
    }
    if (const UHDM::any* r = referent(o); r != nullptr && decls.count(r)) {
      add(n);
      continue;
    }
    // An object declared with one of the types: a type reference has no
    // location (ref_typespec), so its text is found in the declaration --
    // the node of the object's name, or the declaration node containing
    // it.
    // A package: its imports, and the types it qualifies (`pkg::t x;`).
    if (const auto* i = ::any_cast<const UHDM::import_typespec*>(o);
        i != nullptr && packages.count(std::string(i->VpiName()))) {
      add(n);
      continue;
    }
    auto qualifiedByPackage = [&](const UHDM::typespec* t) {
      if (t == nullptr) return false;
      const std::string_view name = t->VpiName();
      const size_t p = name.find("::");
      return p != std::string_view::npos &&
             packages.count(std::string(name.substr(0, p)));
    };
    if (const auto* e = ::any_cast<const UHDM::expr*>(o);
        e != nullptr && e->Typespec() != nullptr &&
        (decls.count(e->Typespec()->Actual_typespec()) ||
         qualifiedByPackage(e->Typespec()->Actual_typespec()))) {
      const UHDM::source_node* decl = isIdentifier(n) ? parentNode(n) : n;
      for (const UHDM::source_node* k : children(decl))
        if (k->VpiSourceKind() == vpiSrcReference) add(k);
      continue;
    }
    const bool unbound = o->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmref_obj &&
                         referent(o) == nullptr;
    if ((unbound || o->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmconstant) &&
        n->VpiSourceKind() == vpiSrcReference) {
      add(n);
      continue;
    }
    if (o->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmrange && isVhdl(n) &&
        scopes.count(declaringScope(o))) {
      std::vector<const UHDM::source_node*> stack{n};
      while (!stack.empty()) {
        const UHDM::source_node* k = stack.back();
        stack.pop_back();
        if (k->VpiSourceKind() == vpiSrcReference) add(k);
        for (const UHDM::source_node* g : children(k)) stack.push_back(g);
      }
      continue;
    }
    if (parameters &&
        o->UhdmType() == UHDM::UHDM_OBJECT_TYPE::uhdmmodule_inst &&
        l->VpiOriginKind() == vpiOriginShared &&
        scopes.count(static_cast<const UHDM::module_inst*>(o)->VpiDefName())) {
      // SV: the instance statement's named overrides; VHDL: the instance's
      // generic map.
      std::vector<const UHDM::source_node*> assocs;
      if (isVhdl(n)) {
        for (const UHDM::source_node* m : children(n, vpiSrcVhdlGenericMap))
          for (const UHDM::source_node* a : children(m, vpiSrcVhdlNamedAssoc))
            for (const UHDM::source_node* f : children(a, vpiSrcFormal))
              assocs.push_back(f);
      } else if (const UHDM::source_node* st = parentNode(n)) {
        for (const UHDM::source_node* a : children(st, vpiSrcSvNamedParam))
          assocs.push_back(a);
      }
      // The formal only: SV's right after the dot, VHDL's in its node.
      for (const UHDM::source_node* a : assocs)
        for (const UHDM::source_node* k : children(a))
          if (isIdentifier(k) &&
              (isVhdl(n) || k->VpiStartOffset() == a->VpiStartOffset() + 1))
            add(k);
    }
  }
  return out;
}

// Every object of `types` named `name` (VpiName, or `<scope>::name`).
inline std::set<const UHDM::any*> objectsNamed(
    const Compiled& c, std::initializer_list<UHDM::UHDM_OBJECT_TYPE> types,
    std::string_view name) {
  std::set<const UHDM::any*> out;
  for (const UHDM::source_link* l : c.links()) {
    const UHDM::any* o = l->Linked_object();
    if (unqualifiedName(o->VpiName()) == name &&
        std::find(types.begin(), types.end(), o->UhdmType()) != types.end())
      out.insert(o);
  }
  return out;
}

// One splice per node, replacing its text with `text`.
inline std::vector<Splice> splicesFor(
    const Compiled& c, const std::vector<const UHDM::source_node*>& nodes,
    const std::string& text) {
  std::vector<Splice> out;
  out.reserve(nodes.size());
  for (const UHDM::source_node* n : nodes) out.push_back(spliceAt(c, n, text));
  return out;
}

// After `edits` were applied: each edited file is its old bytes with only
// the edits, and every other file is unchanged; the new view holds the new
// bytes.
inline void checkBytes(const Compiled& before, const Compiled& after,
                       const std::vector<Splice>& edits) {
  for (const Src& s : before.sources()) {
    SCOPED_TRACE(s.name);
    std::vector<Splice> mine;
    for (const Splice& e : edits)
      if (e.file == s.name) mine.push_back(e);
    const Src* now = after.source(s.name);
    ASSERT_NE(now, nullptr);
    checkOnlySpliced(s.bytes, now->bytes, mine);
    if (!s.onCommandLine && after.file(s.name) == nullptr) continue;
    const UHDM::source_file* f = after.file(s.name);
    ASSERT_NE(f, nullptr);
    EXPECT_EQ(f->VpiSourceContent(), now->bytes);
  }
}

}  // namespace SURELOG::srcview

#endif  // SURELOG_SOURCEVIEWTESTUTIL_H
