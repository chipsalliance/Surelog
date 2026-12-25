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

#include "DesignSession.h"

#include <uhdm/UhdmListener.h>
#include <uhdm/uhdm_types.h>
#include <uhdm/uhdm_vpi_user.h>
#include <uhdm/vpi_uhdm.h>
#include <unistd.h>
#if defined(__CYGWIN__) || defined(__MSYS__)
#include <sys/cygwin.h>
#endif

#include <algorithm>
#include <cctype>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <mutex>
#include <regex>
#include <sstream>

#include "Surelog/API/Surelog.h"
#include "Surelog/CommandLine/CommandLineParser.h"
#include "Surelog/Common/FileSystem.h"
#include "Surelog/Common/PlatformFileSystem.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/ErrorReporting/Location.h"
#include "Surelog/SourceCompile/SymbolTable.h"

namespace SURELOG::mcp {

namespace fs = std::filesystem;
using namespace UHDM;  // NOLINT

namespace {

// A path the client sent, as this runtime names it. A Cygwin/MSYS2 build
// runs under a POSIX layer, but its clients are Windows programs that send
// Windows paths (D:\work\rtl): convert those to the POSIX form
// (/d/work/rtl) the runtime can open. Elsewhere the path is used as given.
fs::path clientPath(const std::string& path) {
#if defined(__CYGWIN__) || defined(__MSYS__)
  const bool drive = path.size() >= 2 &&
                     std::isalpha(static_cast<unsigned char>(path[0])) &&
                     path[1] == ':';
  if (drive || path.find('\\') != std::string::npos) {
    const cygwin_conv_path_t how = CCP_WIN_A_TO_POSIX | CCP_RELATIVE;
    const ssize_t size = cygwin_conv_path(how, path.c_str(), nullptr, 0);
    if (size > 0) {
      std::string posix(static_cast<size_t>(size), '\0');
      if (cygwin_conv_path(how, path.c_str(), posix.data(), posix.size()) ==
          0) {
        posix.resize(std::strlen(posix.c_str()));
        return fs::path(posix);
      }
    }
  }
#endif
  return fs::path(path);
}

// The file system Surelog reads through: the disk, except for the files the
// client edited in memory, which are read from the overlay.
class OverlayFileSystem final : public PlatformFileSystem {
 public:
  OverlayFileSystem(const fs::path& wd,
                    const std::map<std::string, std::string>* overlay)
      : PlatformFileSystem(wd), m_overlay(overlay) {}

  bool filesize(PathId fileId, std::streamsize* result) override {
    if (const std::string* s = find(toPath(fileId))) {
      *result = static_cast<std::streamsize>(s->size());
      return true;
    }
    return PlatformFileSystem::filesize(fileId, result);
  }

 protected:
  std::istream& openInput(const fs::path& filepath,
                          std::ios_base::openmode mode) override {
    if (const std::string* s = find(filepath.string())) {
      std::scoped_lock<std::mutex> lock(m_inputStreamsMutex);
      auto it = m_inputStreams.emplace(new std::istringstream(*s, mode));
      return **it.first;
    }
    return PlatformFileSystem::openInput(filepath, mode);
  }

 private:
  const std::string* find(std::string_view path) const {
    if (m_overlay->empty() || path.empty()) return nullptr;
    auto it = m_overlay->find(fs::path(path).lexically_normal().string());
    return it == m_overlay->end() ? nullptr : &it->second;
  }
  const std::map<std::string, std::string>* m_overlay;
};

std::string lower(std::string_view s) {
  std::string r(s);
  for (char& c : r) c = static_cast<char>(std::tolower((unsigned char)c));
  return r;
}

// "work@top" -> "top".
std::string_view stripLib(std::string_view name) {
  const size_t at = name.find('@');
  return at == std::string_view::npos ? name : name.substr(at + 1);
}

std::string_view trim(std::string_view s) {
  while (!s.empty() && std::isspace((unsigned char)s.front()))
    s.remove_prefix(1);
  while (!s.empty() && std::isspace((unsigned char)s.back()))
    s.remove_suffix(1);
  return s;
}

// The text between the first '(' and the last ')': `.d(data)` -> `data`.
std::string_view parenInner(std::string_view s) {
  const size_t open = s.find('(');
  const size_t close = s.rfind(')');
  if (open == std::string_view::npos || close == std::string_view::npos ||
      close <= open)
    return {};
  return trim(s.substr(open + 1, close - open - 1));
}

// The byte range of parenInner() within a node: `.d(data)` -> `data`.
std::pair<uint32_t, uint32_t> innerRange(const source_node* n) {
  const std::string_view t = n->Source_file()->VpiSourceContent().substr(
      n->VpiStartOffset(), n->VpiEndOffset() - n->VpiStartOffset());
  const std::string_view in = parenInner(t);
  if (in.empty() && t.find('(') == std::string_view::npos)
    return {n->VpiStartOffset(), n->VpiEndOffset()};
  if (in.empty()) {
    const uint32_t at =
        n->VpiStartOffset() + static_cast<uint32_t>(t.find('(')) + 1;
    return {at, at};
  }
  const uint32_t at =
      n->VpiStartOffset() + static_cast<uint32_t>(in.data() - t.data());
  return {at, at + static_cast<uint32_t>(in.size())};
}

const char* originName(int o) {
  switch (o) {
    case vpiOriginExact:
      return "exact";
    case vpiOriginShared:
      return "shared";
    case vpiOriginContaining:
      return "containing";
    case vpiOriginMacro:
      return "macro";
    case vpiOriginSynthetic:
      return "synthetic";
  }
  return "unknown";
}

const char* roleName(int r) {
  switch (r) {
    case vpiRoleDesignUnit:
      return "design_unit";
    case vpiRoleDeclaration:
      return "declaration";
    case vpiRoleInstance:
      return "instance";
    case vpiRoleConnection:
      return "connection";
    case vpiRoleParamOverride:
      return "param_override";
    case vpiRoleRange:
      return "range";
    case vpiRoleStatement:
      return "statement";
    case vpiRoleExpression:
      return "expression";
  }
  return "unknown";
}

std::string nodeKindName(int k) {
  static const std::map<int, const char*> names = {
      {vpiSrcSvModule, "sv_module"},
      {vpiSrcSvInterface, "sv_interface"},
      {vpiSrcSvProgram, "sv_program"},
      {vpiSrcSvPackage, "sv_package"},
      {vpiSrcSvClass, "sv_class"},
      {vpiSrcSvPrimitive, "sv_primitive"},
      {vpiSrcSvChecker, "sv_checker"},
      {vpiSrcSvConfig, "sv_config"},
      {vpiSrcSvInstantiation, "sv_instantiation"},
      {vpiSrcSvInstance, "sv_instance"},
      {vpiSrcSvNamedConn, "sv_named_conn"},
      {vpiSrcSvOrderedConn, "sv_ordered_conn"},
      {vpiSrcSvDotNameConn, "sv_dot_name_conn"},
      {vpiSrcSvWildcardConn, "sv_wildcard_conn"},
      {vpiSrcSvNamedParam, "sv_named_param"},
      {vpiSrcSvOrderedParam, "sv_ordered_param"},
      {vpiSrcSvPortDecl, "sv_port_decl"},
      {vpiSrcSvParamDecl, "sv_param_decl"},
      {vpiSrcSvNetDecl, "sv_net_decl"},
      {vpiSrcSvVarDecl, "sv_var_decl"},
      {vpiSrcSvContAssign, "sv_cont_assign"},
      {vpiSrcSvAlways, "sv_always"},
      {vpiSrcSvInitial, "sv_initial"},
      {vpiSrcSvGenerate, "sv_generate"},
      {vpiSrcSvRange, "sv_range"},
      {vpiSrcSvFunction, "sv_function"},
      {vpiSrcSvTask, "sv_task"},
      {vpiSrcSvImport, "sv_import"},
      {vpiSrcSvTypedef, "sv_typedef"},
      {vpiSrcVhdlEntity, "vhdl_entity"},
      {vpiSrcVhdlArchitecture, "vhdl_architecture"},
      {vpiSrcVhdlPackage, "vhdl_package"},
      {vpiSrcVhdlPackageBody, "vhdl_package_body"},
      {vpiSrcVhdlConfiguration, "vhdl_configuration"},
      {vpiSrcVhdlContext, "vhdl_context"},
      {vpiSrcVhdlLibraryClause, "vhdl_library_clause"},
      {vpiSrcVhdlUseClause, "vhdl_use_clause"},
      {vpiSrcVhdlContextRef, "vhdl_context_ref"},
      {vpiSrcVhdlComponent, "vhdl_component"},
      {vpiSrcVhdlInstance, "vhdl_instance"},
      {vpiSrcVhdlGenericMap, "vhdl_generic_map"},
      {vpiSrcVhdlPortMap, "vhdl_port_map"},
      {vpiSrcVhdlNamedAssoc, "vhdl_named_assoc"},
      {vpiSrcVhdlPositionalAssoc, "vhdl_positional_assoc"},
      {vpiSrcVhdlGenericDecl, "vhdl_generic_decl"},
      {vpiSrcVhdlPortDecl, "vhdl_port_decl"},
      {vpiSrcVhdlSignalDecl, "vhdl_signal_decl"},
      {vpiSrcVhdlConstantDecl, "vhdl_constant_decl"},
      {vpiSrcVhdlProcess, "vhdl_process"},
      {vpiSrcVhdlConcurrentAssign, "vhdl_concurrent_assign"},
      {vpiSrcVhdlGenerate, "vhdl_generate"},
      {vpiSrcVhdlRange, "vhdl_range"},
      {vpiSrcVhdlSubprogram, "vhdl_subprogram"},
      {vpiSrcVhdlBlock, "vhdl_block"},
      {vpiSrcVhdlConfigSpec, "vhdl_config_spec"},
      {vpiSrcVhdlVariableDecl, "vhdl_variable_decl"},
      {vpiSrcVhdlTypeDecl, "vhdl_type_decl"},
      {vpiSrcFormal, "formal"},
      {vpiSrcActual, "actual"},
      {vpiSrcName, "name"},
      {vpiSrcReference, "reference"},
  };
  auto it = names.find(k);
  return it == names.end() ? std::to_string(k) : it->second;
}

template <typename T>
void forEach(const std::vector<T*>* v, const std::function<void(T*)>& f) {
  if (v != nullptr)
    for (T* e : *v) f(e);
}

const scope* asScope(const any* o) { return any_cast<const scope*>(o); }

// The design object a reference resolves to.
const any* referent(const any* o) {
  if (o == nullptr) return nullptr;
  if (const auto* r = any_cast<const ref_obj*>(o)) return r->Actual_group();
  if (const auto* r = any_cast<const bit_select*>(o)) return r->Actual_group();
  if (const auto* r = any_cast<const part_select*>(o)) return r->Actual_group();
  if (const auto* r = any_cast<const indexed_part_select*>(o))
    return r->Actual_group();
  if (const auto* r = any_cast<const var_select*>(o)) return r->Actual_group();
  return nullptr;
}

bool isReference(const any* o) {
  switch (o->UhdmType()) {
    case uhdmref_obj:
    case uhdmbit_select:
    case uhdmpart_select:
    case uhdmindexed_part_select:
    case uhdmvar_select:
      return true;
    default:
      return false;
  }
}

// "UINT:8" -> "8", "BIN:1010" -> "'b1010".
std::string constText(std::string_view v) {
  const size_t colon = v.find(':');
  if (colon == std::string_view::npos) return std::string(v);
  const std::string_view kind = v.substr(0, colon);
  const std::string_view val = v.substr(colon + 1);
  if (kind == "UINT" || kind == "INT" || kind == "DEC" || kind == "REAL")
    return std::string(val);
  if (kind == "BIN") return "'b" + std::string(val);
  if (kind == "HEX") return "'h" + std::string(val);
  if (kind == "OCT") return "'o" + std::string(val);
  if (kind == "STRING") return "\"" + std::string(val) + "\"";
  return std::string(val);
}

// The value of an expression, if the elaborator folded it to a constant.
bool constInt(const any* e, int64_t& out) {
  const auto* c = any_cast<const constant*>(e);
  if (c == nullptr) return false;
  const std::string t = constText(c->VpiValue());
  if (t.empty() || !(std::isdigit((unsigned char)t[0]) || t[0] == '-'))
    return false;
  char* end = nullptr;
  out = std::strtoll(t.c_str(), &end, 10);
  return end != nullptr && *end == 0;
}

std::string exprText(const any* e) {
  if (e == nullptr) return "";
  if (const auto* c = any_cast<const constant*>(e)) {
    if (!c->VpiDecompile().empty()) return std::string(c->VpiDecompile());
    return constText(c->VpiValue());
  }
  if (const auto* x = any_cast<const expr*>(e)) {
    if (!x->VpiDecompile().empty()) return std::string(x->VpiDecompile());
  }
  if (!e->VpiName().empty()) return std::string(e->VpiName());
  return "<" + UhdmName(e->UhdmType()) + ">";
}

const typespec* typespecOf(const any* o) {
  if (o == nullptr) return nullptr;
  const ref_typespec* rt = nullptr;
  if (const auto* p = any_cast<const ports*>(o))
    rt = p->Typespec();
  else if (const auto* x = any_cast<const expr*>(o))
    rt = x->Typespec();
  return rt ? rt->Actual_typespec() : nullptr;
}

const char* dirName(int d) {
  switch (d) {
    case vpiInput:
      return "input";
    case vpiOutput:
      return "output";
    case vpiInout:
      return "inout";
    case vpiMixedIO:
      return "mixed";
    case vpiNoDirection:
      return "none";
  }
  return "unknown";
}

std::string languageOf(const any* o) {
  if (const auto* i = any_cast<const UHDM::instance*>(o))
    return i->VpiLanguage() == vpiVhdlLanguage ? "VHDL" : "SV";
  return "SV";
}

}  // namespace

Revision::Revision() = default;
Revision::~Revision() {
  if (compiler != nullptr) shutdown_compiler(compiler);
}

DesignSession::DesignSession() = default;
DesignSession::~DesignSession() = default;

// ---------------------------------------------------------------- compile

std::unique_ptr<Revision> DesignSession::compile(double* seconds) {
  static OverlayFileSystem* fileSystem = nullptr;
  static fs::path fileSystemDir;
  if (fileSystem == nullptr || fileSystemDir != m_cwd) {
    // Surelog resolves relative paths against the file system's working
    // directory.  The old instance is leaked on purpose: a revision still
    // holds PathIds it interned.
    fileSystem = new OverlayFileSystem(m_cwd, &m_overlay);
    fileSystemDir = m_cwd;
    FileSystem::setInstance(fileSystem);
  }
  auto r = std::make_unique<Revision>();
  r->id = m_nextId++;
  r->symbols = std::make_unique<SymbolTable>();
  r->errors = std::make_unique<ErrorContainer>(r->symbols.get());
  r->clp = std::make_unique<CommandLineParser>(r->errors.get(),
                                               r->symbols.get(), false, false);
  std::vector<std::string> argv{"surelog-mcp"};
  for (const std::string& a : m_args) argv.push_back(a);
  for (const char* a :
       {"-parse", "-elabuhdm", "-sourceview", "-nouhdm", "-nostdout", "-o"})
    argv.emplace_back(a);
  argv.push_back(m_outDir.string());
  std::vector<const char*> cargv;
  cargv.reserve(argv.size());
  for (const std::string& a : argv) cargv.push_back(a.c_str());

  const auto t0 = std::chrono::steady_clock::now();
  const bool parsed =
      r->clp->parseCommandLine(static_cast<int>(cargv.size()), cargv.data());
  if (parsed) r->compiler = start_compiler(r->clp.get());
  const auto t1 = std::chrono::steady_clock::now();
  r->seconds = std::chrono::duration<double>(t1 - t0).count();
  if (seconds != nullptr) *seconds = r->seconds;
  if (r->compiler != nullptr) {
    if (vpiHandle h = get_uhdm_design(r->compiler)) {
      r->design = static_cast<const design*>(
          reinterpret_cast<const uhdm_handle*>(h)->object);
      r->view = r->design->Source_view();
    }
  }
  index(*r);
  return r;
}

std::string DesignSession::fullName(const InstNode* n) {
  if (const scope* s = asScope(n->obj)) return std::string(s->VpiFullName());
  return "";
}

void DesignSession::index(Revision& r) {
  if (r.view != nullptr) {
    forEach<source_link>(r.view->Source_links(), [&](source_link* l) {
      r.links[l->Linked_object()].push_back(l);
      r.nodeLinks[l->Source_node()].push_back(l);
    });
    forEach<source_file>(r.view->Source_files(), [&](source_file* f) {
      r.files[fs::path(f->VpiPhysicalPath()).lexically_normal().string()] = f;
    });
  }
  if (r.design == nullptr) return;
  // An SV definition has no name of its own, only its definition name.
  forEach<module_inst>(r.design->AllModules(), [&](module_inst* m) {
    const std::string def(m->VpiDefName().empty() ? m->VpiName()
                                                  : m->VpiDefName());
    r.defs.emplace(std::string(stripLib(def)), m);
    r.defs.emplace(def, m);
  });
  forEach<interface_inst>(r.design->AllInterfaces(), [&](interface_inst* m) {
    const std::string def(m->VpiDefName().empty() ? m->VpiName()
                                                  : m->VpiDefName());
    r.defs.emplace(std::string(stripLib(def)), m);
  });

  std::function<void(const any*, InstNode*, InstNode*, const std::string&,
                     const std::string&, const any*)>
      add;
  auto addChildren = [&](const any* o, InstNode* self, InstNode* owner) {
    auto visitGsa = [&](gen_scope_array* gsa) {
      forEach<gen_scope>(gsa->Gen_scopes(), [&](gen_scope* gs) {
        add(gs, self, owner, std::string(gsa->VpiName()), "generate", gsa);
      });
    };
    if (const auto* m = any_cast<const module_inst*>(o)) {
      forEach<module_inst>(m->Modules(), [&](module_inst* c) {
        add(c, self, nullptr, std::string(c->VpiName()), "instance", nullptr);
      });
      forEach<interface_inst>(m->Interfaces(), [&](interface_inst* c) {
        add(c, self, nullptr, std::string(c->VpiName()), "interface", nullptr);
      });
      forEach<gen_scope_array>(m->Gen_scope_arrays(), visitGsa);
    } else if (const auto* g = any_cast<const gen_scope*>(o)) {
      forEach<module_inst>(g->Modules(), [&](module_inst* c) {
        add(c, self, nullptr, std::string(c->VpiName()), "instance", nullptr);
      });
      forEach<interface_inst>(g->Interfaces(), [&](interface_inst* c) {
        add(c, self, nullptr, std::string(c->VpiName()), "interface", nullptr);
      });
      forEach<gen_scope_array>(g->Gen_scope_arrays(), visitGsa);
    } else if (const auto* i = any_cast<const interface_inst*>(o)) {
      forEach<gen_scope_array>(i->Gen_scope_arrays(), visitGsa);
    }
  };
  add = [&](const any* o, InstNode* parent, InstNode* owner,
            const std::string& name, const std::string& kind,
            const any* array) {
    r.nodes.emplace_back();
    InstNode* n = &r.nodes.back();
    n->obj = o;
    n->array = array;
    n->name = std::string(stripLib(name));
    n->kind = kind;
    n->parent = parent;
    n->owner = owner != nullptr ? owner : n;
    n->path = parent ? parent->path + "." + n->name : n->name;
    if (parent != nullptr)
      parent->children.push_back(n);
    else
      r.tops.push_back(n);
    r.byPath.emplace(n->path, n);
    r.byPathLower.emplace(lower(n->path), n);
    addChildren(o, n, kind == "generate" ? n->owner : nullptr);
  };
  forEach<module_inst>(r.design->TopModules(), [&](module_inst* m) {
    // The synthetic module that binds VHDL instances of SV modules.
    if (m->VpiName().find("surelog_vhdl_sv_bind") != std::string_view::npos)
      return;
    add(m, nullptr, nullptr, std::string(m->VpiName()), "instance", nullptr);
  });
}

const Revision& DesignSession::rev() const {
  if (!m_rev) throw ToolError{"no design loaded: call load_design first"};
  return *m_rev;
}

void DesignSession::checkRevision(const json& args) const {
  if (!args.contains("revision")) return;
  std::string want;
  if (args["revision"].is_string())
    want = args["revision"].get<std::string>();
  else if (args["revision"].is_number_integer())
    want = "r" + std::to_string(args["revision"].get<int>());
  const std::string have = "r" + std::to_string(rev().id);
  if (!want.empty() && want != have)
    throw ToolError{"stale: revision " + want + " was replaced by " + have +
                    "; paths, spans and hashes from " + want +
                    " must be queried again"};
}

json DesignSession::withRevision(json result) const {
  json out;
  out["revision"] = m_rev ? "r" + std::to_string(m_rev->id) : "";
  for (auto& [k, v] : result.items()) out[k] = std::move(v);
  if (!m_dirty.empty()) {
    // Edits applied since this revision was compiled: the answers above
    // describe the design before them.
    json files = json::array();
    for (const std::string& f : m_dirty) files.push_back(relName(f));
    out["pending_edits"] = std::move(files);
  }
  return out;
}

// ---------------------------------------------------------------- spans

std::pair<uint32_t, uint32_t> DesignSession::lineCol(const source_file* f,
                                                     uint32_t offset) const {
  std::vector<uint32_t>& starts = m_rev->lines[f];
  if (starts.empty()) {
    const std::string_view b = f->VpiSourceContent();
    starts.push_back(0);
    for (uint32_t i = 0; i < b.size(); ++i)
      if (b[i] == '\n') starts.push_back(i + 1);
  }
  const auto it = std::upper_bound(starts.begin(), starts.end(), offset);
  const uint32_t line = static_cast<uint32_t>(it - starts.begin());
  return {line, offset - starts[line - 1] + 1};
}

int64_t DesignSession::offsetOf(const source_file* f, int64_t line,
                                int64_t col) const {
  lineCol(f, 0);  // builds the line table
  const std::vector<uint32_t>& starts = m_rev->lines[f];
  if (line < 1 || line > static_cast<int64_t>(starts.size())) return -1;
  const int64_t off = starts[line - 1] + std::max<int64_t>(col, 1) - 1;
  return std::min<int64_t>(off, f->VpiSourceContent().size());
}

std::string DesignSession::relName(std::string_view physical) const {
  const fs::path p(physical);
  const fs::path rel = p.lexically_relative(m_cwd);
  if (!rel.empty() && rel.native()[0] != '.') return rel.string();
  return p.string();
}

json DesignSession::spanJson(const source_file* f, uint32_t start,
                             uint32_t end) const {
  // Compact: an LLM reads these by the hundred.  "at" is line:col-line:col
  // (1-based, the end exclusive), "bytes" the half-open byte range.
  json j;
  j["file"] = relName(f->VpiPhysicalPath());
  const auto [l0, c0] = lineCol(f, start);
  const auto [l1, c1] = lineCol(f, end);
  j["at"] = std::to_string(l0) + ":" + std::to_string(c0) + "-" +
            std::to_string(l1) + ":" + std::to_string(c1);
  j["bytes"] = {start, end};
  return j;
}

json DesignSession::nodeSpan(const source_node* n) const {
  if (n == nullptr) return nullptr;
  return spanJson(n->Source_file(), n->VpiStartOffset(), n->VpiEndOffset());
}

std::string_view DesignSession::nodeText(const source_node* n) const {
  if (n == nullptr) return {};
  return n->Source_file()->VpiSourceContent().substr(
      n->VpiStartOffset(), n->VpiEndOffset() - n->VpiStartOffset());
}

std::string DesignSession::clip(std::string_view text, size_t max) const {
  if (text.size() <= max) return std::string(text);
  return std::string(text.substr(0, max)) + "...";
}

const source_file* DesignSession::fileByName(std::string_view name) const {
  const Revision& r = rev();
  fs::path p = clientPath(std::string(name));
  if (p.is_relative()) p = m_cwd / p;
  auto it = r.files.find(p.lexically_normal().string());
  if (it != r.files.end()) return it->second;
  // A suffix match: "top.sv" for "/work/rtl/top.sv", when unique.
  const source_file* found = nullptr;
  for (const auto& [path, f] : r.files) {
    if (path.size() >= name.size() &&
        path.compare(path.size() - name.size(), name.size(), name) == 0 &&
        (path.size() == name.size() ||
         path[path.size() - name.size() - 1] == '/')) {
      if (found != nullptr) return nullptr;
      found = f;
    }
  }
  return found;
}

// ---------------------------------------------------------------- links

const std::vector<const source_link*>& DesignSession::linksOf(
    const any* o) const {
  static const std::vector<const source_link*> none;
  auto it = m_rev->links.find(o);
  return it == m_rev->links.end() ? none : it->second;
}

// The link that best gives `o`'s text: for `instPath` if given, of `role`
// if given, exact before shared before containing.
const source_link* DesignSession::bestLink(const any* o,
                                           std::string_view instPath,
                                           int role) const {
  const source_link* best = nullptr;
  int bestScore = -1;
  for (const source_link* l : linksOf(o)) {
    if (role != 0 && l->VpiLinkRole() != role) continue;
    int score = 0;
    if (!instPath.empty() && l->VpiInstancePath() == instPath) score += 8;
    switch (l->VpiOriginKind()) {
      case vpiOriginExact:
        score += 4;
        break;
      case vpiOriginShared:
      case vpiOriginMacro:
        score += 3;
        break;
      case vpiOriginContaining:
        score += 1;
        break;
      default:
        break;
    }
    if (score > bestScore) {
      bestScore = score;
      best = l;
    }
  }
  return best;
}

const source_node* DesignSession::instanceNode(const InstNode* n) const {
  const std::string full = fullName(n);
  const source_link* l = bestLink(n->obj, full, vpiRoleInstance);
  if (l == nullptr) l = bestLink(n->obj, full);
  if (l == nullptr && n->array != nullptr) {
    const std::string parent = n->parent ? fullName(n->parent->owner) : "";
    l = bestLink(n->array, parent);
  }
  return l ? l->Source_node() : nullptr;
}

std::vector<const InstNode*> DesignSession::sharingText(
    const InstNode* n) const {
  const Revision& r = rev();
  if (r.byInstanceNode.empty())
    for (const InstNode& x : r.nodes)
      if (const source_node* s = instanceNode(&x))
        r.byInstanceNode[s].push_back(&x);
  std::vector<const InstNode*> out;
  if (const source_node* s = instanceNode(n)) {
    auto it = r.byInstanceNode.find(s);
    if (it != r.byInstanceNode.end())
      for (const InstNode* x : it->second)
        if (x != n) out.push_back(x);
  }
  return out;
}

const source_node* DesignSession::definitionNode(
    std::string_view defName) const {
  const Revision& r = rev();
  auto it = r.defs.find(std::string(stripLib(defName)));
  if (it == r.defs.end()) it = r.defs.find(std::string(defName));
  if (it == r.defs.end()) return nullptr;
  const source_link* l = bestLink(it->second, "", vpiRoleDesignUnit);
  return l ? l->Source_node() : nullptr;
}

std::vector<const source_node*> DesignSession::architectureNodes(
    std::string_view entity) const {
  std::vector<const source_node*> out;
  const std::string want = lower(entity);
  for (const auto& [path, f] : rev().files) {
    forEach<source_node>(f->Source_nodes(), [&](source_node* n) {
      if (n->VpiSourceKind() != vpiSrcVhdlArchitecture) return;
      // `architecture rtl of vreg`: the first reference is the entity.
      const source_node* ent = nullptr;
      forEach<source_node>(n->Source_nodes(), [&](source_node* c) {
        if (ent == nullptr && c->VpiSourceKind() == vpiSrcReference) ent = c;
      });
      if (ent != nullptr && lower(ent->VpiName()) == want) out.push_back(n);
    });
  }
  return out;
}

// ---------------------------------------------------------------- hierarchy

InstNode* DesignSession::resolve(std::string_view path) const {
  const Revision& r = rev();
  std::string p(trim(path));
  if (p.find('@') != std::string::npos) p = std::string(stripLib(p));
  auto it = r.byPath.find(p);
  if (it != r.byPath.end()) return it->second;
  auto lt = r.byPathLower.find(lower(p));
  if (lt != r.byPathLower.end()) return lt->second;
  return nullptr;
}

// "top.u_fast.d" -> (node top.u_fast, "d").
std::pair<InstNode*, std::string> DesignSession::resolveMember(
    std::string_view path) const {
  std::string p(trim(path));
  if (p.find('@') != std::string::npos) p = std::string(stripLib(p));
  // The longest prefix that is a scope; a member may hold '.' (a field).
  for (size_t dot = p.rfind('.'); dot != std::string::npos;
       dot = dot == 0 ? std::string::npos : p.rfind('.', dot - 1)) {
    if (InstNode* n = resolve(p.substr(0, dot))) return {n, p.substr(dot + 1)};
  }
  return {nullptr, p};
}

json DesignSession::nodeSummary(const InstNode* n, bool withSpan) const {
  json j;
  j["path"] = n->path;
  j["kind"] = n->kind;
  if (const auto* i = any_cast<const UHDM::instance*>(n->obj)) {
    j["definition"] = std::string(stripLib(i->VpiDefName()));
    j["language"] = languageOf(i);
    const std::string_view lib = i->VhpiLibLogicalNameP().empty()
                                     ? i->VpiLibrary()
                                     : i->VhpiLibLogicalNameP();
    j["library"] = lib.empty() ? "work" : std::string(lib);
    if (const auto* m = any_cast<const module_inst*>(n->obj)) {
      if (!m->VpiArchitectureName().empty())
        j["architecture"] = std::string(m->VpiArchitectureName());
      if (!m->VhpiCompNameP().empty())
        j["component"] = std::string(m->VhpiCompNameP());
    }
  }
  if (withSpan) {
    if (const source_node* sn = instanceNode(n)) j["span"] = nodeSpan(sn);
  }
  return j;
}

json DesignSession::hierarchyJson(const InstNode* n, int depth,
                                  int& budget) const {
  json j = nodeSummary(n);
  --budget;
  if (!n->children.empty()) {
    if (depth <= 0) {
      j["children_omitted"] = n->children.size();
    } else {
      json kids = json::array();
      for (const InstNode* c : n->children) {
        if (budget <= 0) {
          j["truncated"] = true;
          break;
        }
        kids.push_back(hierarchyJson(c, depth - 1, budget));
      }
      j["children"] = std::move(kids);
    }
  }
  return j;
}

// ---------------------------------------------------------------- tools

json DesignSession::loadDesign(const json& args) {
  std::vector<std::string> argv;
  if (args.contains("args")) {
    if (!args["args"].is_array())
      throw ToolError{"'args' must be an array of strings"};
    for (const json& a : args["args"]) argv.push_back(a.get<std::string>());
  }
  if (args.contains("file_list"))
    for (const std::string& f :
         {std::string("-f"),
          clientPath(args["file_list"].get<std::string>()).string()})
      argv.push_back(f);
  if (argv.empty())
    throw ToolError{"give 'args' (a Surelog command line) or 'file_list'"};
  fs::path cwd = args.contains("cwd")
                     ? clientPath(args["cwd"].get<std::string>())
                     : fs::current_path();
  std::error_code ec;
  cwd = fs::canonical(cwd, ec);
  if (ec) throw ToolError{"cwd: " + ec.message()};
  m_cwd = cwd;
  m_args = argv;
  if (m_outDir.empty()) {
    const char* tmp = std::getenv("SURELOG_MCP_TMPDIR");
    fs::path base = tmp ? fs::path(tmp) : fs::temp_directory_path();
    m_outDir = base / ("surelog-mcp-" + std::to_string(::getpid()));
    fs::create_directories(m_outDir, ec);
  }
  m_overlay.clear();
  m_dirty.clear();
  m_rev.reset();  // shut the previous compiler down first
  double seconds = 0;
  m_rev = compile(&seconds);
  m_firstSeconds = seconds;
  json out;
  out["compile_seconds"] = seconds;
  json tops = json::array();
  for (const InstNode* t : m_rev->tops) tops.push_back(nodeSummary(t));
  out["tops"] = std::move(tops);
  out["instances"] = m_rev->nodes.size();
  out["files"] = m_rev->files.size();
  out["diagnostics"] = diagnosticCounts();
  if (m_rev->design == nullptr)
    out["note"] = "no design was produced: see the diagnostics tool";
  else if (m_rev->view == nullptr)
    out["note"] = "the design has no source view: spans are unavailable";
  return withRevision(std::move(out));
}

json DesignSession::listTops(const json& args) {
  checkRevision(args);
  json tops = json::array();
  for (const InstNode* t : rev().tops) tops.push_back(nodeSummary(t));
  return withRevision({{"tops", std::move(tops)}});
}

json DesignSession::hierarchy(const json& args) {
  checkRevision(args);
  const int depth = args.value("depth", 3);
  int budget = args.value("limit", 200);
  json roots = json::array();
  if (args.contains("path") && !args["path"].get<std::string>().empty()) {
    const InstNode* n = resolve(args["path"].get<std::string>());
    if (n == nullptr)
      throw ToolError{"no instance '" + args["path"].get<std::string>() + "'"};
    roots.push_back(hierarchyJson(n, depth, budget));
  } else {
    for (const InstNode* t : rev().tops) {
      if (budget <= 0) break;
      roots.push_back(hierarchyJson(t, depth, budget));
    }
  }
  json out{{"hierarchy", std::move(roots)}};
  if (budget <= 0) out["truncated"] = true;
  return withRevision(std::move(out));
}

json DesignSession::boundsOf(const any* obj) const {
  const typespec* ts = typespecOf(obj);
  if (const any* a = referent(obj); ts == nullptr && a != nullptr)
    ts = typespecOf(a);
  if (ts == nullptr) return nullptr;
  json dims = json::array();
  bool complete = true;
  bool integer = false;
  std::function<void(const typespec*)> walk = [&](const typespec* t) {
    const VectorOfrange* ranges = nullptr;
    const ref_typespec* elem = nullptr;
    if (const auto* l = any_cast<const logic_typespec*>(t)) {
      ranges = l->Ranges();
      elem = l->Elem_typespec();
    } else if (const auto* b = any_cast<const bit_typespec*>(t)) {
      ranges = b->Ranges();
    } else if (const auto* a = any_cast<const array_typespec*>(t)) {
      ranges = a->Ranges();
      elem = a->Elem_typespec();
    } else if (const auto* p = any_cast<const packed_array_typespec*>(t)) {
      ranges = p->Ranges();
      elem = p->Elem_typespec();
    } else if (any_cast<const int_typespec*>(t) != nullptr ||
               any_cast<const integer_typespec*>(t) != nullptr) {
      integer = true;
      return;
    }
    if (ranges != nullptr) {
      for (const range* rg : *ranges) {
        int64_t l = 0, r = 0;
        json d;
        if (constInt(rg->Left_expr(), l) && constInt(rg->Right_expr(), r)) {
          d["left"] = l;
          d["right"] = r;
        } else {
          d["left_expr"] = exprText(rg->Left_expr());
          d["right_expr"] = exprText(rg->Right_expr());
          complete = false;
        }
        dims.push_back(std::move(d));
      }
    }
    if (elem != nullptr && elem->Actual_typespec() != nullptr)
      walk(elem->Actual_typespec());
  };
  walk(ts);
  json j;
  if (!ts->VpiName().empty())
    j["type"] = std::string(ts->VpiName());
  else
    j["type"] = UhdmName(ts->UhdmType());
  if (integer && dims.empty()) {
    j["kind"] = "integer";
    return j;
  }
  if (complete) {
    int64_t width = 1;
    std::string text;
    const std::string file = lower(ts->VpiFile());
    const bool vhdl =
        languageOf(obj) == "VHDL" ||
        (file.size() > 4 && (file.compare(file.size() - 4, 4, ".vhd") == 0 ||
                             file.compare(file.size() - 5, 5, ".vhdl") == 0));
    for (const json& d : dims) {
      const int64_t l = d["left"].get<int64_t>(), r = d["right"].get<int64_t>();
      width *= (l >= r ? l - r : r - l) + 1;
      if (vhdl)
        text += (text.empty() ? "" : ", ") + std::to_string(l) +
                (l >= r ? " downto " : " to ") + std::to_string(r);
      else
        text += "[" + std::to_string(l) + ":" + std::to_string(r) + "]";
    }
    if (!dims.empty()) {
      j["text"] = text;
      j["width"] = width;
    } else {
      j["width"] = 1;
    }
  } else {
    j["evaluated"] = false;
    j["dims"] = std::move(dims);
  }
  return j;
}

namespace {
// The association children of an instance node, in source order: SV
// connections / parameters, VHDL port / generic map associations.
struct Assoc {
  std::string formal;  // empty for a positional one
  const source_node* node = nullptr;
  const source_node* actual = nullptr;  // VHDL: the actual part
  std::string form;
};

std::vector<Assoc> associations(const source_node* inst, bool generics) {
  std::vector<Assoc> out;
  if (inst == nullptr) return out;
  auto visit = [&](const source_node* holder) {
    forEach<source_node>(holder->Source_nodes(), [&](source_node* c) {
      Assoc a;
      a.node = c;
      switch (c->VpiSourceKind()) {
        case vpiSrcSvNamedConn:
          if (generics) return;
          a.formal = std::string(c->VpiName());
          a.form = "named";
          break;
        case vpiSrcSvOrderedConn:
          if (generics) return;
          a.form = "ordered";
          break;
        case vpiSrcSvDotNameConn:
          if (generics) return;
          a.formal = std::string(c->VpiName());
          a.form = "dot_name";
          break;
        case vpiSrcSvWildcardConn:
          if (generics) return;
          a.form = "wildcard";
          break;
        case vpiSrcSvNamedParam:
          if (!generics) return;
          a.formal = std::string(c->VpiName());
          a.form = "named";
          break;
        case vpiSrcSvOrderedParam:
          if (!generics) return;
          a.form = "ordered";
          break;
        case vpiSrcVhdlNamedAssoc:
        case vpiSrcVhdlPositionalAssoc:
          a.form = c->VpiSourceKind() == vpiSrcVhdlNamedAssoc ? "named"
                                                              : "positional";
          forEach<source_node>(c->Source_nodes(), [&](source_node* p) {
            if (p->VpiSourceKind() == vpiSrcActual) a.actual = p;
            if (p->VpiSourceKind() == vpiSrcFormal)
              a.formal =
                  std::string(p->Source_file()->VpiSourceContent().substr(
                      p->VpiStartOffset(),
                      p->VpiEndOffset() - p->VpiStartOffset()));
          });
          if (a.formal.empty() && a.form == "named")
            a.formal = std::string(c->VpiName());
          break;
        default:
          return;
      }
      out.push_back(a);
    });
  };
  if (inst->VpiSourceKind() == vpiSrcVhdlInstance) {
    forEach<source_node>(inst->Source_nodes(), [&](source_node* c) {
      if (c->VpiSourceKind() ==
          (generics ? vpiSrcVhdlGenericMap : vpiSrcVhdlPortMap))
        visit(c);
    });
  } else if (generics) {
    // SV parameters are on the instantiation, around the instance.
    if (const auto* p = any_cast<const source_node*>(inst->VpiParent());
        p != nullptr && p->VpiSourceKind() == vpiSrcSvInstantiation)
      visit(p);
  } else {
    visit(inst);
  }
  return out;
}

bool sameName(std::string_view a, std::string_view b, bool vhdl) {
  return vhdl ? lower(a) == lower(b) : a == b;
}
}  // namespace

json DesignSession::paramsOf(const InstNode* n) const {
  json out = json::array();
  const auto* inst = any_cast<const UHDM::instance*>(n->obj);
  if (inst == nullptr) return out;
  const std::string full = fullName(n);
  const source_node* instNode = instanceNode(n);
  const std::vector<Assoc> overrides = associations(instNode, true);
  // The parent's parameters, for relayed values.
  std::map<std::string, std::string> parentParams;
  if (n->parent != nullptr) {
    if (const auto* p = any_cast<const scope*>(n->parent->owner->obj))
      forEach<param_assign>(p->Param_assigns(), [&](param_assign* pa) {
        if (pa->Lhs() != nullptr)
          parentParams[lower(pa->Lhs()->VpiName())] = exprText(pa->Rhs());
      });
  }
  int position = 0;
  forEach<param_assign>(inst->Param_assigns(), [&](param_assign* pa) {
    const any* lhs = pa->Lhs();
    if (lhs == nullptr) return;
    json p;
    p["name"] = std::string(lhs->VpiName());
    bool local = false;
    if (const auto* prm = any_cast<const parameter*>(lhs))
      local = prm->VpiLocalParam();
    if (any_cast<const type_parameter*>(lhs) != nullptr) p["kind"] = "type";
    p["value"] = exprText(pa->Rhs());
    if (local) p["local"] = true;
    // The declaration and its written default.
    if (const source_link* l = bestLink(lhs, full, vpiRoleDeclaration)) {
      const source_node* name = l->Source_node();
      p["decl_span"] = nodeSpan(name);
      p["written_name"] = std::string(nodeText(name));
      if (const auto* decl = any_cast<const source_node*>(name->VpiParent())) {
        const std::string_view text = nodeText(decl);
        const size_t after = name->VpiEndOffset() - decl->VpiStartOffset();
        std::string_view rest = text.substr(std::min(after, text.size()));
        size_t eq = rest.find(":=");
        size_t skip = 2;
        if (eq == std::string_view::npos) {
          eq = rest.find('=');
          skip = 1;
        }
        if (eq != std::string_view::npos) {
          const std::string_view def = trim(rest.substr(eq + skip));
          p["default_text"] = std::string(def);
          const uint32_t at = decl->VpiStartOffset() +
                              static_cast<uint32_t>(def.data() - text.data());
          p["default_span"] = spanJson(decl->Source_file(), at,
                                       at + static_cast<uint32_t>(def.size()));
        }
      }
    }
    // The override written at the instance, by name or by position.
    const Assoc* ov = nullptr;
    for (const Assoc& a : overrides)
      if (!a.formal.empty() &&
          sameName(a.formal, lhs->VpiName(), true /* parameters: by name */))
        ov = &a;
    if (ov == nullptr && !local) {
      int k = 0;
      for (const Assoc& a : overrides) {
        if (!a.formal.empty()) continue;
        if (k++ == position) ov = &a;
      }
    }
    if (!local) ++position;
    if (ov != nullptr) {
      const source_node* act = ov->actual;
      std::string text =
          act ? std::string(nodeText(act))
              : (ov->form == "named"
                     ? std::string(parenInner(nodeText(ov->node)))
                     : std::string(nodeText(ov->node)));
      p["status"] = "overridden";
      p["override_text"] = text;
      p["override_form"] = ov->form;
      if (act != nullptr) {
        p["override_span"] = nodeSpan(act);
      } else if (ov->form == "named") {
        const auto [a, b] = innerRange(ov->node);
        p["override_span"] = spanJson(ov->node->Source_file(), a, b);
      } else {
        p["override_span"] = nodeSpan(ov->node);
      }
      p["assoc_span"] = nodeSpan(ov->node);
      // Relayed: the override names a parameter of the parent.
      json via = json::array();
      std::function<void(const source_node*)> refs = [&](const source_node* s) {
        if (s->VpiSourceKind() == vpiSrcReference) {
          auto it = parentParams.find(lower(s->VpiName()));
          if (it != parentParams.end())
            via.push_back({{"parameter", std::string(s->VpiName())},
                           {"value", it->second}});
        }
        forEach<source_node>(s->Source_nodes(), refs);
      };
      refs(act ? act : ov->node);
      if (!via.empty()) {
        p["status"] = "relayed";
        p["relayed_from"] = std::move(via);
      }
    } else {
      p["status"] = local ? "local" : "default";
    }
    out.push_back(std::move(p));
  });
  return out;
}

json DesignSession::portsOf(const InstNode* n, size_t limit) const {
  json out = json::array();
  const auto* m = any_cast<const module_inst*>(n->obj);
  if (m == nullptr) return out;
  const std::string full = fullName(n);
  const source_node* instNode = instanceNode(n);
  const bool parentVhdl =
      instNode != nullptr &&
      instNode->Source_file()->VpiLanguage() == vpiVhdlLanguage;
  const bool childVhdl = m->VpiLanguage() == vpiVhdlLanguage;
  const std::vector<Assoc> conns = associations(instNode, false);
  bool wildcard = false;
  for (const Assoc& a : conns)
    if (a.form == "wildcard") wildcard = true;
  int index = 0;
  forEach<port>(m->Ports(), [&](port* p) {
    const int position = index++;
    if (out.size() >= limit) return;
    json j;
    j["name"] = std::string(p->VpiName());
    j["direction"] = dirName(p->VpiDirection());
    const any* low = p->Low_conn();
    json b = boundsOf(low != nullptr ? low : p);
    if (b.is_null()) b = boundsOf(p);
    if (!b.is_null()) j["bounds"] = b;
    // The declaration, as written in the definition.
    const source_link* dl = bestLink(p, full, vpiRoleConnection);
    if (dl == nullptr || dl->Source_node()->VpiSourceKind() != vpiSrcName) {
      if (const any* net = referent(low)) dl = bestLink(net, full);
    }
    if (dl != nullptr && dl->Source_node()->VpiSourceKind() == vpiSrcName) {
      const source_node* name = dl->Source_node();
      if (const auto* decl = any_cast<const source_node*>(name->VpiParent())) {
        j["decl"] = clip(nodeText(decl));
        j["decl_span"] = nodeSpan(decl);
        std::string ranges;
        forEach<source_node>(decl->Source_nodes(), [&](source_node* c) {
          if (c->VpiSourceKind() == vpiSrcSvRange ||
              c->VpiSourceKind() == vpiSrcVhdlRange)
            ranges += std::string(ranges.empty() ? "" : " ") +
                      std::string(nodeText(c));
        });
        if (!ranges.empty()) j["range_text"] = ranges;
      }
    }
    // The connection, as written at the instance.
    if (instNode != nullptr && n->parent != nullptr) {
      const Assoc* found = nullptr;
      for (const Assoc& a : conns)
        if (!a.formal.empty() &&
            sameName(a.formal, p->VpiName(), parentVhdl || childVhdl))
          found = &a;
      if (found == nullptr) {
        int k = 0;
        for (const Assoc& a : conns) {
          if (!a.formal.empty() || a.form == "wildcard") continue;
          if (k++ == position) found = &a;
        }
      }
      json c;
      if (found != nullptr) {
        std::string text;
        json span = nodeSpan(found->node);
        if (found->actual != nullptr) {
          text = std::string(nodeText(found->actual));
          span = nodeSpan(found->actual);
        } else if (found->form == "named") {
          text = std::string(parenInner(nodeText(found->node)));
          const auto [a, b] = innerRange(found->node);
          span = spanJson(found->node->Source_file(), a, b);
        } else if (found->form == "dot_name") {
          text = std::string(p->VpiName());
        } else {
          text = std::string(nodeText(found->node));
        }
        c["form"] = found->form;
        if (text.empty() || lower(text) == "open") {
          c["open"] = true;
          c["actual"] = text.empty() ? "" : text;
        } else {
          c["actual"] = text;
        }
        c["actual_span"] = span;
        c["assoc_span"] = nodeSpan(found->node);
      } else if (wildcard) {
        c["form"] = "wildcard";
        c["actual"] = std::string(p->VpiName());
      } else {
        c["form"] = "omitted";
      }
      if (const any* hi = p->High_conn()) {
        const any* target = referent(hi);
        if (target != nullptr) {
          std::string tn(target->VpiName());
          if (const auto* nt = any_cast<const nets*>(target))
            tn = std::string(nt->VpiFullName());
          else if (const auto* vr = any_cast<const variables*>(target))
            tn = std::string(vr->VpiFullName());
          c["bound_to"] = std::string(stripLib(tn));
        }
        json hb = boundsOf(hi);
        if (!hb.is_null()) c["actual_bounds"] = hb;
      }
      j["connection"] = std::move(c);
    }
    out.push_back(std::move(j));
  });
  return out;
}

json DesignSession::instance(const json& args) {
  checkRevision(args);
  const std::string path = args.value("path", "");
  const InstNode* n = resolve(path);
  if (n == nullptr) throw ToolError{"no instance '" + path + "'"};
  json out = nodeSummary(n);
  if (n->parent != nullptr) out["parent"] = n->parent->path;
  // Generate siblings (and the other instances of a multi-instance
  // statement written once) share this instance's text: an edit there
  // changes all of them.
  if (const std::vector<const InstNode*> sh = sharingText(n); !sh.empty()) {
    json paths = json::array();
    for (const InstNode* x : sh) paths.push_back(x->path);
    out["text_shared_with"] = std::move(paths);
  }
  if (const auto* i = any_cast<const UHDM::instance*>(n->obj)) {
    json def;
    if (const source_node* d = definitionNode(i->VpiDefName()))
      def["span"] = nodeSpan(d);
    if (const auto* m = any_cast<const module_inst*>(n->obj);
        m != nullptr && !m->VpiArchitectureName().empty()) {
      for (const source_node* a : architectureNodes(stripLib(i->VpiDefName())))
        if (lower(a->VpiName()) == lower(m->VpiArchitectureName()))
          def["architecture_span"] = nodeSpan(a);
    }
    // A VHDL component instantiation: the component declaration in the
    // instantiating architecture, the interface the binding goes through.
    if (const auto* m = any_cast<const module_inst*>(n->obj);
        m != nullptr && !m->VhpiCompNameP().empty()) {
      const source_node* arch = instanceNode(n);
      while (arch != nullptr && arch->VpiSourceKind() != vpiSrcVhdlArchitecture)
        arch = any_cast<const source_node*>(arch->VpiParent());
      if (arch != nullptr)
        forEach<source_node>(arch->Source_nodes(), [&](source_node* c) {
          if (c->VpiSourceKind() == vpiSrcVhdlComponent &&
              lower(c->VpiName()) == lower(m->VhpiCompNameP()))
            def["component_span"] = nodeSpan(c);
        });
    }
    if (!def.empty()) out["definition_source"] = std::move(def);
    out["parameters"] = paramsOf(n);
    out["ports"] = portsOf(n, args.value("limit", 100));
  }
  json kids = json::array();
  for (const InstNode* c : n->children)
    kids.push_back({{"path", c->path}, {"kind", c->kind}});
  out["children"] = std::move(kids);
  return withRevision(std::move(out));
}

json DesignSession::find(const json& args) {
  checkRevision(args);
  const std::string pattern = args.value("pattern", "");
  if (pattern.empty()) throw ToolError{"'pattern' is required"};
  std::regex re;
  try {
    re = std::regex(pattern, std::regex::icase | std::regex::ECMAScript);
  } catch (const std::regex_error& e) {
    throw ToolError{std::string("bad pattern: ") + e.what()};
  }
  const std::string kind = args.value("kind", "any");
  const size_t limit = args.value("limit", 50);
  json hits = json::array();
  size_t total = 0;
  auto add = [&](json h) {
    ++total;
    if (hits.size() < limit) hits.push_back(std::move(h));
  };
  const Revision& r = rev();
  auto want = [&](std::string_view k) { return kind == "any" || kind == k; };
  if (want("definition")) {
    std::set<const UHDM::instance*> seen;
    for (const auto& [name, m] : r.defs) {
      if (name.find('@') != std::string::npos || !seen.insert(m).second)
        continue;
      if (!std::regex_search(name, re)) continue;
      json h{
          {"kind", "definition"}, {"name", name}, {"language", languageOf(m)}};
      if (const source_node* d = definitionNode(name)) h["span"] = nodeSpan(d);
      add(std::move(h));
    }
    forEach<package>(
        r.design ? r.design->AllPackages() : nullptr, [&](package* p) {
          const std::string name(stripLib(p->VpiName()));
          if (name == "builtin" || !std::regex_search(name, re)) return;
          json h{{"kind", "package"}, {"name", name}};
          if (const source_link* l = bestLink(p, "", vpiRoleDesignUnit))
            h["span"] = nodeSpan(l->Source_node());
          add(std::move(h));
        });
  }
  for (const InstNode& n : r.nodes) {
    if (want("instance") && std::regex_search(n.name, re)) {
      json h = nodeSummary(&n);
      h["kind"] = n.kind;
      add(std::move(h));
    }
    const auto* s = asScope(n.obj);
    if (s == nullptr) continue;
    const std::string full = fullName(&n);
    auto member = [&](const any* o, const char* k) {
      const std::string name(o->VpiName());
      if (name.empty() || !std::regex_search(name, re)) return;
      json h{{"kind", k}, {"path", n.path + "." + name}};
      if (const source_link* l = bestLink(o, full, vpiRoleDeclaration))
        h["span"] = nodeSpan(l->Source_node());
      add(std::move(h));
    };
    if (want("parameter"))
      forEach<param_assign>(s->Param_assigns(), [&](param_assign* pa) {
        if (pa->Lhs()) member(pa->Lhs(), "parameter");
      });
    std::set<std::string> portNames;
    if (const auto* m = any_cast<const module_inst*>(n.obj))
      forEach<port>(m->Ports(), [&](port* p) {
        portNames.insert(std::string(p->VpiName()));
        if (want("port")) member(p, "port");
      });
    if (want("signal")) {
      auto sig = [&](const any* o) {
        if (portNames.count(std::string(o->VpiName())) == 0)
          member(o, "signal");
      };
      if (const auto* i = any_cast<const UHDM::instance*>(n.obj))
        forEach<net>(i->Nets(), [&](net* x) { sig(x); });
      if (const auto* g = any_cast<const gen_scope*>(n.obj))
        forEach<net>(g->Nets(), [&](net* x) { sig(x); });
      forEach<variables>(s->Variables(), [&](variables* x) { sig(x); });
    }
  }
  json out{{"matches", std::move(hits)}, {"total", total}};
  if (total > limit) out["truncated"] = true;
  return withRevision(std::move(out));
}

json DesignSession::declaration(const json& args) {
  checkRevision(args);
  const std::string path = args.value("path", "");
  json out;
  if (const InstNode* n = resolve(path)) {
    out = nodeSummary(n);
    if (const auto* i = any_cast<const UHDM::instance*>(n->obj)) {
      if (const source_node* d = definitionNode(i->VpiDefName())) {
        out["definition_span"] = nodeSpan(d);
        out["definition_text"] = clip(nodeText(d), 400);
      }
    }
    return withRevision(std::move(out));
  }
  auto [n, member] = resolveMember(path);
  if (n == nullptr) {
    // A definition name.
    if (const source_node* d = definitionNode(path)) {
      out["kind"] = "definition";
      out["name"] = std::string(stripLib(path));
      out["span"] = nodeSpan(d);
      out["text"] = clip(nodeText(d), 400);
      json archs = json::array();
      for (const source_node* a : architectureNodes(stripLib(path)))
        archs.push_back(
            {{"name", std::string(a->VpiName())}, {"span", nodeSpan(a)}});
      if (!archs.empty()) out["architectures"] = std::move(archs);
      return withRevision(std::move(out));
    }
    throw ToolError{"nothing named '" + path + "'"};
  }
  const std::string full = fullName(n);
  const auto* s = asScope(n->obj);
  const any* found = nullptr;
  const char* kind = "";
  const bool vhdl = languageOf(n->owner->obj) == "VHDL";
  auto match = [&](const any* o, const char* k) {
    if (found == nullptr && o != nullptr &&
        sameName(o->VpiName(), member, vhdl)) {
      found = o;
      kind = k;
    }
  };
  if (const auto* m = any_cast<const module_inst*>(n->obj))
    forEach<port>(m->Ports(), [&](port* p) { match(p, "port"); });
  if (const auto* i = any_cast<const UHDM::instance*>(n->obj))
    forEach<net>(i->Nets(), [&](net* x) { match(x, "net"); });
  if (const auto* g = any_cast<const gen_scope*>(n->obj))
    forEach<net>(g->Nets(), [&](net* x) { match(x, "net"); });
  if (s != nullptr) {
    forEach<variables>(s->Variables(),
                       [&](variables* x) { match(x, "variable"); });
    forEach<param_assign>(s->Param_assigns(), [&](param_assign* pa) {
      match(pa->Lhs(), "parameter");
    });
  }
  if (found == nullptr)
    throw ToolError{"no member '" + member + "' in " + n->path};
  out["path"] = n->path + "." + std::string(found->VpiName());
  out["kind"] = kind;
  out["language"] = languageOf(n->owner->obj);
  const source_link* l = bestLink(found, full, vpiRoleDeclaration);
  if (l == nullptr) l = bestLink(found, full);
  if (std::string_view(kind) == "port") {
    const any* low = any_cast<const port*>(found)->Low_conn();
    out["direction"] = dirName(any_cast<const port*>(found)->VpiDirection());
    if (const source_link* nl =
            bestLink(referent(low), full, vpiRoleDeclaration))
      l = nl;
    json b = boundsOf(low);
    if (b.is_null()) b = boundsOf(found);
    if (!b.is_null()) out["bounds"] = std::move(b);
  } else {
    json b = boundsOf(found);
    if (!b.is_null()) out["bounds"] = std::move(b);
  }
  if (any_cast<const parameter*>(found) != nullptr) {
    forEach<param_assign>(s->Param_assigns(), [&](param_assign* a) {
      if (a->Lhs() == found) out["value"] = exprText(a->Rhs());
    });
  }
  if (l != nullptr) {
    const source_node* name = l->Source_node();
    out["origin"] = originName(l->VpiOriginKind());
    out["name_span"] = nodeSpan(name);
    if (const auto* decl = any_cast<const source_node*>(name->VpiParent());
        decl != nullptr && name->VpiSourceKind() == vpiSrcName) {
      out["decl_kind"] = nodeKindName(decl->VpiSourceKind());
      out["decl_span"] = nodeSpan(decl);
      out["decl_text"] = clip(nodeText(decl), 400);
      std::string ranges;
      forEach<source_node>(decl->Source_nodes(), [&](source_node* c) {
        if (c->VpiSourceKind() == vpiSrcSvRange ||
            c->VpiSourceKind() == vpiSrcVhdlRange)
          ranges +=
              std::string(ranges.empty() ? "" : " ") + std::string(nodeText(c));
      });
      if (!ranges.empty()) out["range_text"] = ranges;
    }
  } else {
    out["note"] = "no source link: the object has no editable text";
  }
  return withRevision(std::move(out));
}

// ------------------------------------------------------------ connectivity

namespace {
// Finds the references to a set of objects under one statement or process,
// with the ancestors that say how each one is used.
class RefFinder final : public UhdmListener {
 public:
  struct Hit {
    const any* ref;
    std::vector<const any*> stack;  // ancestors, outermost first
  };
  // `fence`: objects the walk must not enter -- the scopes and the design.
  // The listener follows every relation, VpiParent included, so without
  // them a walk from one statement reaches the whole design.
  RefFinder(const std::set<const any*>& targets, std::string_view name,
            bool byName, const std::vector<const any*>& fence)
      : m_targets(targets), m_name(name), m_byName(byName) {
    for (const any* f : fence) visited.insert(f);
  }
  std::vector<Hit> hits;

  void enterAny(const any* const o) override {
    if (!isReference(o)) return;
    // Not inside a declaration (a net's range, a typespec).
    for (const any* a : callstack) {
      switch (a->UhdmType()) {
        case uhdmlogic_net:
        case uhdmnet_bit:
        case uhdmlogic_var:
        case uhdmref_typespec:
        case uhdmparameter:
        case uhdmparam_assign:
          return;
        default:
          break;
      }
      if (isReference(a)) return;  // the actual of a reference
    }
    const any* target = referent(o);
    const bool hit = (target != nullptr && m_targets.count(target) != 0) ||
                     (m_byName && target == nullptr && o->VpiName() == m_name);
    if (o->VpiName() == m_name && std::getenv("SURELOG_MCP_DEBUG") != nullptr) {
      std::cerr << (hit ? "hit " : "miss ")
                << (target ? UhdmName(target->UhdmType()) : "-") << " ";
      std::cerr << "hit " << UhdmName(o->UhdmType()) << " " << o->VpiName()
                << " " << o->VpiLineNo() << ":" << o->VpiColumnNo() << " <";
      for (const any* a : callstack)
        std::cerr << " " << UhdmName(a->UhdmType()) << "@" << a->VpiLineNo();
      std::cerr << "\n";
    }
    if (hit) hits.push_back({o, callstack});
  }

 private:
  const std::set<const any*>& m_targets;
  std::string m_name;
  bool m_byName;
};
}  // namespace

json DesignSession::connectivity(const json& args, std::string_view mode) {
  checkRevision(args);
  const std::string path = args.value("path", "");
  const size_t limit = args.value("limit", 50);
  auto [n, member] = resolveMember(path);
  if (n == nullptr) throw ToolError{"no signal '" + path + "'"};
  InstNode* owner = n->owner;
  const std::string full = fullName(owner);
  const bool vhdl = languageOf(owner->obj) == "VHDL";
  // The objects that are this signal: the net / variable, and the port.
  std::set<const any*> targets;
  const port* thePort = nullptr;
  auto match = [&](const any* o) {
    if (o != nullptr && sameName(o->VpiName(), member, vhdl)) targets.insert(o);
  };
  if (const auto* i = any_cast<const UHDM::instance*>(n->obj))
    forEach<net>(i->Nets(), [&](net* x) { match(x); });
  if (const auto* g = any_cast<const gen_scope*>(n->obj))
    forEach<net>(g->Nets(), [&](net* x) { match(x); });
  if (const auto* s = asScope(n->obj))
    forEach<variables>(s->Variables(), [&](variables* x) { match(x); });
  if (const auto* m = any_cast<const module_inst*>(n->obj))
    forEach<port>(m->Ports(), [&](port* p) {
      if (sameName(p->VpiName(), member, vhdl)) {
        thePort = p;
        if (const any* a = referent(p->Low_conn())) targets.insert(a);
      }
    });
  if (targets.empty() && thePort == nullptr)
    throw ToolError{"no signal '" + member + "' in " + n->path};
  const std::string sigName = targets.empty()
                                  ? std::string(member)
                                  : std::string((*targets.begin())->VpiName());

  json drivers = json::array(), loads = json::array(), sens = json::array();
  json incomplete = json::array();
  size_t total = 0;
  auto push = [&](json& list, json e) {
    ++total;
    if (list.size() < limit) list.push_back(std::move(e));
  };
  auto spanOf = [&](const any* o, const std::string& inst) -> json {
    if (const source_link* l = bestLink(o, inst)) {
      json s = nodeSpan(l->Source_node());
      if (l->VpiOriginKind() == vpiOriginContaining) s["containing"] = true;
      return s;
    }
    return nullptr;
  };
  auto stmtOf = [&](const any* o, const std::string& inst, json& e) {
    if (const source_link* l = bestLink(o, inst)) {
      e["statement_span"] = nodeSpan(l->Source_node());
      e["statement_text"] = clip(nodeText(l->Source_node()), 200);
    }
  };

  // The port, seen from the parent: an input is driven by the parent's
  // actual, an output is read by it.
  if (thePort != nullptr) {
    json e;
    e["via"] = "port";
    e["port"] = std::string(thePort->VpiName());
    e["direction"] = dirName(thePort->VpiDirection());
    if (owner->parent != nullptr) {
      const json ports = portsOf(owner, 1000);
      for (const json& p : ports)
        if (p["name"] == thePort->VpiName() && p.contains("connection"))
          e["parent_connection"] = p["connection"];
      e["parent"] = owner->parent->path;
    } else {
      e["parent"] = nullptr;
      e["note"] = "a top-level port: driven or read outside the design";
    }
    const int d = thePort->VpiDirection();
    if (d == vpiInput || d == vpiInout) push(drivers, e);
    if (d == vpiOutput || d == vpiInout) push(loads, e);
    if (d != vpiInput && d != vpiOutput && d != vpiInout)
      incomplete.push_back("port direction " + std::string(dirName(d)));
  }

  std::vector<const any*> fence;
  fence.push_back(rev().design);
  for (const InstNode& x : rev().nodes) fence.push_back(x.obj);
  // Statements and processes of this scope, and the child instances'
  // connections.
  bool nameFallback = false;
  std::function<void(const InstNode*)> scan = [&](const InstNode* sc) {
    std::vector<const any*> roots;
    if (const auto* m = any_cast<const module_inst*>(sc->obj)) {
      forEach<cont_assign>(m->Cont_assigns(),
                           [&](cont_assign* c) { roots.push_back(c); });
      forEach<process_stmt>(m->Process(),
                            [&](process_stmt* p) { roots.push_back(p); });
    } else if (const auto* g = any_cast<const gen_scope*>(sc->obj)) {
      forEach<cont_assign>(g->Cont_assigns(),
                           [&](cont_assign* c) { roots.push_back(c); });
      forEach<process_stmt>(g->Process(),
                            [&](process_stmt* p) { roots.push_back(p); });
    }
    for (const any* root : roots) {
      RefFinder f(targets, sigName, true, fence);
      f.listenAny(root);
      for (const RefFinder::Hit& h : f.hits) {
        if (referent(h.ref) == nullptr) nameFallback = true;
        json e;
        e["ref_span"] = spanOf(h.ref, full);
        // The nearest ancestor that decides the use.
        std::vector<const any*> st = h.stack;
        st.push_back(h.ref);
        const char* use = "read";
        const any* stmt = root;
        for (size_t i = st.size() - 1; i-- > 0;) {
          const any* a = st[i];
          const any* child = st[i + 1];
          if (const auto* ca = any_cast<const cont_assign*>(a)) {
            use = ca->Lhs() == child ? "write" : "read";
            e["via"] = "continuous_assign";
            stmt = a;
            break;
          }
          if (const auto* as = any_cast<const assignment*>(a)) {
            use = as->Lhs() == child ? "write" : "read";
            e["via"] =
                as->VpiBlocking() ? "blocking_assign" : "nonblocking_assign";
            stmt = a;
            break;
          }
          if (any_cast<const event_control*>(a) != nullptr &&
              any_cast<const event_control*>(a)->VpiCondition() == child) {
            use = "sensitivity";
            e["via"] = "event_control";
            stmt = a;
            break;
          }
          if (const auto* fc = any_cast<const func_call*>(a)) {
            const std::string fn = lower(fc->VpiName());
            if (fn == "rising_edge" || fn == "falling_edge") {
              use = "sensitivity";
              e["via"] = "clock_test";
              stmt = a;
              break;
            }
          }
          if (any_cast<const task_call*>(a) != nullptr) {
            use = "unknown";
            e["via"] = "task_argument";
            stmt = a;
            incomplete.push_back("a task call argument at " +
                                 std::string(a->VpiFile()) + ":" +
                                 std::to_string(a->VpiLineNo()));
            break;
          }
          if (const auto* is = any_cast<const if_stmt*>(a);
              is != nullptr && is->VpiCondition() == child) {
            use = "read";
            e["via"] = "condition";
            stmt = a;
            break;
          }
          if (const auto* ie = any_cast<const if_else*>(a);
              ie != nullptr && ie->VpiCondition() == child) {
            use = "read";
            e["via"] = "condition";
            stmt = a;
            break;
          }
          if (const auto* cs = any_cast<const case_stmt*>(a);
              cs != nullptr && cs->VpiCondition() == child) {
            use = "read";
            e["via"] = "case_selector";
            stmt = a;
            break;
          }
        }
        if (!e.contains("via")) e["via"] = "expression";
        if (h.ref->UhdmType() != uhdmref_obj) {
          e["select"] = true;
          e["select_kind"] = UhdmName(h.ref->UhdmType());
        }
        stmtOf(stmt, full, e);
        if (!e.contains("statement_span")) stmtOf(root, full, e);
        if (const source_link* pl = bestLink(root, full)) {
          if (root != stmt) e["process_span"] = nodeSpan(pl->Source_node());
        }
        e["scope"] = sc->path;
        const std::string u = use;
        if (u == "write")
          push(drivers, e);
        else if (u == "sensitivity")
          push(sens, e);
        else if (u == "unknown") {
          push(drivers, e);
          push(loads, e);
        } else {
          push(loads, e);
        }
      }
    }
    // Child instances whose connections name the signal.
    for (const InstNode* c : sc->children) {
      if (c->kind == "generate") {
        scan(c);
        continue;
      }
      const auto* cm = any_cast<const module_inst*>(c->obj);
      if (cm == nullptr) {
        incomplete.push_back("interface instance " + c->path +
                             " is not followed");
        continue;
      }
      forEach<port>(cm->Ports(), [&](port* p) {
        RefFinder f(targets, sigName, false, fence);
        if (p->High_conn() == nullptr) return;
        f.listenAny(p->High_conn());
        if (f.hits.empty()) return;
        json e;
        e["via"] = "port_connection";
        e["instance"] = c->path;
        e["port"] = std::string(p->VpiName());
        e["direction"] = dirName(p->VpiDirection());
        e["child_language"] = languageOf(cm);
        e["ref_span"] = spanOf(f.hits.front().ref, fullName(c));
        if (e["ref_span"].is_null())
          e["ref_span"] = spanOf(f.hits.front().ref, full);
        if (f.hits.front().ref->UhdmType() != uhdmref_obj) e["select"] = true;
        const int d = p->VpiDirection();
        if (d == vpiOutput || d == vpiInout) push(drivers, e);
        if (d == vpiInput || d == vpiInout) push(loads, e);
        if (d != vpiInput && d != vpiOutput && d != vpiInout) {
          push(drivers, e);
          incomplete.push_back("port " + c->path + "." +
                               std::string(p->VpiName()) + " has no direction");
        }
      });
    }
  };
  scan(owner);
  if (nameFallback)
    incomplete.push_back(
        "some references had no binding and were matched by name");
  incomplete.push_back(
      "hierarchical references from other scopes are not searched");

  json out;
  out["signal"] = owner->path + "." + sigName;
  out["language"] = languageOf(owner->obj);
  if (mode == "drivers" || mode == "references") out["drivers"] = drivers;
  if (mode == "loads" || mode == "references") out["loads"] = loads;
  if (mode == "references" || mode == "loads") out["sensitivity"] = sens;
  out["complete"] = incomplete.size() == 1;  // the hierarchical caveat only
  out["notes"] = incomplete;
  if (mode == "drivers" && drivers.empty())
    out["summary"] = incomplete.size() == 1
                         ? "no driver found in this scope (undriven unless "
                           "written by a hierarchical reference)"
                         : "no driver found, but the search is incomplete";
  if (total > limit * 3) out["truncated"] = true;
  return withRevision(std::move(out));
}

// ---------------------------------------------------------------- source

json DesignSession::source(const json& args) {
  checkRevision(args);
  const std::string name = args.value("file", "");
  const source_file* f = fileByName(name);
  if (f == nullptr) throw ToolError{"no file '" + name + "' in the design"};
  if (m_dirty.count(physicalOf(f)) != 0)
    return editedSource(args, physicalOf(f));
  const std::string_view bytes = f->VpiSourceContent();
  int64_t start = 0, end = static_cast<int64_t>(bytes.size());
  if (args.contains("start")) start = args["start"].get<int64_t>();
  if (args.contains("end")) end = args["end"].get<int64_t>();
  if (args.contains("line")) {
    const int64_t l0 = args["line"].get<int64_t>();
    const int64_t l1 = args.value("end_line", l0);
    start = offsetOf(f, l0, 1);
    end = offsetOf(f, l1 + 1, 1);
    if (end < 0) end = static_cast<int64_t>(bytes.size());
  }
  if (start < 0 || end < start || end > static_cast<int64_t>(bytes.size()))
    throw ToolError{"range out of the file"};
  const size_t max = args.value("max_bytes", 16384);
  json out =
      spanJson(f, static_cast<uint32_t>(start), static_cast<uint32_t>(end));
  out["language"] = f->VpiLanguage() == vpiVhdlLanguage ? "VHDL" : "SV";
  out["content_hash"] = std::string(f->VpiContentHash());
  std::string_view text = bytes.substr(start, end - start);
  if (text.size() > max) {
    text = text.substr(0, max);
    out["truncated"] = true;
  }
  out["text"] = std::string(text);
  return withRevision(std::move(out));
}

json DesignSession::objectAt(const json& args) {
  checkRevision(args);
  const std::string name = args.value("file", "");
  const source_file* f = fileByName(name);
  if (f == nullptr) throw ToolError{"no file '" + name + "' in the design"};
  int64_t off = args.contains("offset")
                    ? args["offset"].get<int64_t>()
                    : offsetOf(f, args.value("line", 1), args.value("col", 1));
  if (off < 0) throw ToolError{"position out of the file"};
  // The nodes covering the position, outermost first.
  std::vector<const source_node*> chain;
  std::function<void(const VectorOfsource_node*)> walk =
      [&](const VectorOfsource_node* v) {
        if (v == nullptr) return;
        for (const source_node* n : *v) {
          if (n->VpiStartOffset() <= off && off < n->VpiEndOffset()) {
            chain.push_back(n);
            walk(n->Source_nodes());
            return;
          }
        }
      };
  walk(f->Source_nodes());
  const size_t limit = args.value("limit", 20);
  json nodes = json::array(), objects = json::array();
  for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
    const source_node* n = *it;
    nodes.push_back({{"kind", nodeKindName(n->VpiSourceKind())},
                     {"name", std::string(n->VpiName())},
                     {"span", nodeSpan(n)}});
    auto lt = m_rev->nodeLinks.find(n);
    if (lt == m_rev->nodeLinks.end()) continue;
    for (const source_link* l : lt->second) {
      if (objects.size() >= limit) break;
      const any* o = l->Linked_object();
      json j{{"type", UhdmName(o->UhdmType())},
             {"name", std::string(o->VpiName())},
             {"origin", originName(l->VpiOriginKind())},
             {"role", roleName(l->VpiLinkRole())},
             {"node", nodeKindName(n->VpiSourceKind())}};
      if (!l->VpiInstancePath().empty())
        j["instance"] = std::string(stripLib(l->VpiInstancePath()));
      else
        j["view"] = "folded";
      objects.push_back(std::move(j));
    }
  }
  json out{{"nodes", std::move(nodes)}, {"objects", std::move(objects)}};
  return withRevision(std::move(out));
}

namespace {
// An internal error of the source view itself, not of the design: the
// source view tried to link an object its model does not allow (Surelog
// #4632, VHDL record aggregates).  Reported apart, so a clean design does
// not read as a broken one.
bool isSourceViewInternal(const Error& e, const std::string& msg) {
  return e.getType() == ErrorDefinition::UHDM_WRONG_OBJECT_TYPE &&
         msg.find("source_linked_group") != std::string::npos;
}

std::string formatError(ErrorContainer* errors, const Error& e) {
  // A fresh copy: the original is marked reported once printed (even with
  // -nostdout), and a reported message formats to nothing.
  const Error fresh(e.getType(), e.getLocations());
  auto [msg, reported, fatal] = errors->createErrorMessage(fresh, false);
  (void)reported;
  (void)fatal;
  while (!msg.empty() && (msg.back() == '\n' || msg.back() == '\r'))
    msg.pop_back();
  return msg;
}
}  // namespace

json DesignSession::diagnosticCounts() const {
  const ErrorContainer::Stats st = m_rev->errors->getErrorStats();
  int internal = 0;
  for (const Error& e : m_rev->errors->getErrors())
    if (e.getType() == ErrorDefinition::UHDM_WRONG_OBJECT_TYPE &&
        isSourceViewInternal(e, formatError(m_rev->errors.get(), e)))
      ++internal;
  json out{{"fatal", st.nbFatal},
           {"syntax", st.nbSyntax},
           {"error", st.nbError - internal},
           {"warning", st.nbWarning}};
  if (internal != 0) {
    out["source_view_internal"] = internal;
    out["source_view_note"] =
        "internal source-view errors (Surelog #4632): the objects involved "
        "have no source link; the design itself is not affected";
  }
  return out;
}

json DesignSession::diagnostics(const json& args) {
  checkRevision(args);
  const Revision& r = rev();
  const std::string minSev = args.value("severity", "warning");
  const size_t limit = args.value("limit", 50);
  auto rank = [](ErrorDefinition::ErrorSeverity s) {
    switch (s) {
      case ErrorDefinition::FATAL:
        return 0;
      case ErrorDefinition::SYNTAX:
        return 1;
      case ErrorDefinition::ERROR:
        return 2;
      case ErrorDefinition::WARNING:
        return 3;
      case ErrorDefinition::NOTE:
        return 4;
      default:
        return 5;
    }
  };
  const int maxRank = minSev == "error"     ? 2
                      : minSev == "warning" ? 3
                      : minSev == "note"    ? 4
                                            : 5;
  const bool wantInternal = args.value("source_view_internal", false);
  const auto& info = ErrorDefinition::getErrorInfoMap();
  json list = json::array();
  size_t total = 0;
  for (const Error& e : r.errors->getErrors()) {
    auto it = info.find(e.getType());
    const ErrorDefinition::ErrorSeverity sev =
        it == info.end() ? ErrorDefinition::INFO : it->second.m_severity;
    if (rank(sev) > maxRank) continue;
    const std::string msg = formatError(r.errors.get(), e);
    const bool internal = isSourceViewInternal(e, msg);
    if (internal && !wantInternal) continue;
    ++total;
    if (list.size() >= limit) continue;
    json d{{"severity", internal         ? "source_view_internal"
                        : rank(sev) == 0 ? "fatal"
                        : rank(sev) == 1 ? "syntax"
                        : rank(sev) == 2 ? "error"
                        : rank(sev) == 3 ? "warning"
                                         : "note"},
           {"message", msg}};
    if (!e.getLocations().empty()) {
      const Location& loc = e.getLocations().front();
      if (loc.m_fileId) {
        const std::string p(FileSystem::getInstance()->toPath(loc.m_fileId));
        d["file"] = relName(p);
        d["line"] = loc.m_line;
        d["col"] = loc.m_column;
        auto ft = r.files.find(fs::path(p).lexically_normal().string());
        if (ft != r.files.end() && loc.m_line > 0) {
          const int64_t s = offsetOf(ft->second, loc.m_line, loc.m_column);
          if (s >= 0) d["start"] = s;
        }
      }
    }
    list.push_back(std::move(d));
  }
  json out{{"diagnostics", std::move(list)}, {"total", total}};
  if (total > limit) out["truncated"] = true;
  return withRevision(std::move(out));
}

json DesignSession::files(const json& args) {
  checkRevision(args);
  json list = json::array();
  for (const auto& [path, f] : rev().files) {
    json j{{"file", relName(path)},
           {"language", f->VpiLanguage() == vpiVhdlLanguage ? "VHDL" : "SV"},
           {"library", f->VhpiLibLogicalNameP().empty()
                           ? "work"
                           : std::string(f->VhpiLibLogicalNameP())},
           {"order", f->VpiFileOrder()},
           {"bytes", f->VpiSourceContent().size()},
           {"content_hash", std::string(f->VpiContentHash())}};
    if (f->VpiSynthetic()) j["synthetic"] = true;
    if (m_overlay.count(path)) j["edited_in_memory"] = true;
    list.push_back(std::move(j));
  }
  std::sort(list.begin(), list.end(), [](const json& a, const json& b) {
    return a["order"].get<int>() < b["order"].get<int>();
  });
  return withRevision({{"files", std::move(list)}});
}

// ------------------------------------------------------------------ edits

namespace {

std::string fnv1a64(std::string_view s) {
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

std::vector<uint32_t> lineStarts(std::string_view b) {
  std::vector<uint32_t> starts{0};
  for (uint32_t i = 0; i < b.size(); ++i)
    if (b[i] == '\n') starts.push_back(i + 1);
  return starts;
}

std::string lineColText(const std::vector<uint32_t>& starts, uint32_t off) {
  const auto it = std::upper_bound(starts.begin(), starts.end(), off);
  const uint32_t line = static_cast<uint32_t>(it - starts.begin());
  return std::to_string(line) + ":" +
         std::to_string(off - starts[line - 1] + 1);
}

// The lines of `b`, each with its line ending.
std::vector<std::string_view> splitLines(std::string_view b) {
  std::vector<std::string_view> out;
  size_t at = 0;
  while (at < b.size()) {
    const size_t nl = b.find('\n', at);
    const size_t end = nl == std::string_view::npos ? b.size() : nl + 1;
    out.push_back(b.substr(at, end - at));
    at = end;
  }
  return out;
}

// A unified diff of `before` -> `after`, where the edits changed the bytes
// [s_i, e_i) of `before`: one hunk per group of nearby edits, 3 lines of
// context.
std::string unifiedDiff(const std::string& name, const std::string& before,
                        const std::string& after,
                        const std::vector<Edit>& edits) {
  const std::vector<std::string_view> a = splitLines(before);
  const std::vector<std::string_view> b = splitLines(after);
  const std::vector<uint32_t> sa = lineStarts(before);
  auto lineOf = [](const std::vector<uint32_t>& st, uint32_t off) {
    return static_cast<int64_t>(std::upper_bound(st.begin(), st.end(), off) -
                                st.begin()) -
           1;  // 0-based
  };
  // Old line range [a0, a1) each edit touches, and its line delta.
  struct Range {
    int64_t a0, a1, delta;
  };
  std::vector<Range> ranges;
  for (const Edit& e : edits) {
    const int64_t a0 = lineOf(sa, e.start);
    int64_t a1 = lineOf(sa, e.end > e.start ? e.end - 1 : e.start) + 1;
    a1 = std::max(a1, a0 + 1);
    int64_t oldNl = 0, newNl = 0;
    for (uint32_t i = e.start; i < e.end; ++i) oldNl += before[i] == '\n';
    for (char c : e.text) newNl += c == '\n';
    ranges.push_back({a0, std::min<int64_t>(a1, a.size()), newNl - oldNl});
  }
  std::string out = "--- a/" + name + "\n+++ b/" + name + "\n";
  constexpr int64_t kContext = 3;
  int64_t shift = 0;  // new line index - old line index before a group
  for (size_t i = 0; i < ranges.size();) {
    size_t j = i;
    int64_t a0 = std::max<int64_t>(0, ranges[i].a0 - kContext);
    int64_t a1 = ranges[i].a1;
    int64_t delta = ranges[i].delta;
    while (j + 1 < ranges.size() &&
           ranges[j + 1].a0 - kContext <= a1 + kContext) {
      ++j;
      a1 = std::max(a1, ranges[j].a1);
      delta += ranges[j].delta;
    }
    a1 = std::min<int64_t>(static_cast<int64_t>(a.size()), a1 + kContext);
    const int64_t b0 = a0 + shift;
    const int64_t b1 =
        std::min<int64_t>(static_cast<int64_t>(b.size()), a1 + shift + delta);
    out += "@@ -" + std::to_string(a0 + 1) + "," + std::to_string(a1 - a0) +
           " +" + std::to_string(b0 + 1) + "," + std::to_string(b1 - b0) +
           " @@\n";
    // The unchanged prefix and suffix of the window are context; the rest
    // is removed / added.
    int64_t pre = 0;
    while (a0 + pre < a1 && b0 + pre < b1 && a[a0 + pre] == b[b0 + pre]) ++pre;
    int64_t suf = 0;
    while (a1 - suf - 1 >= a0 + pre && b1 - suf - 1 >= b0 + pre &&
           a[a1 - suf - 1] == b[b1 - suf - 1])
      ++suf;
    auto emit = [&](char tag, std::string_view line) {
      out += tag;
      out += line;
      if (line.empty() || line.back() != '\n')
        out += "\n\\ No newline at end of file\n";
    };
    for (int64_t k = a0; k < a0 + pre; ++k) emit(' ', a[k]);
    for (int64_t k = a0 + pre; k < a1 - suf; ++k) emit('-', a[k]);
    for (int64_t k = b0 + pre; k < b1 - suf; ++k) emit('+', b[k]);
    for (int64_t k = a1 - suf; k < a1; ++k) emit(' ', a[k]);
    shift += delta;
    i = j + 1;
  }
  return out;
}

}  // namespace

std::string DesignSession::physicalOf(const source_file* f) const {
  return fs::path(f->VpiPhysicalPath()).lexically_normal().string();
}

std::string DesignSession::currentContent(const std::string& physical) const {
  auto it = m_overlay.find(physical);
  if (it != m_overlay.end()) return it->second;
  auto ft = rev().files.find(physical);
  if (ft != rev().files.end())
    return std::string(ft->second->VpiSourceContent());
  std::ifstream in(physical, std::ios::binary);
  std::ostringstream ss;
  ss << in.rdbuf();
  return ss.str();
}

// The source tool on a file edited since the revision was compiled: its
// current bytes, not the revision's.
json DesignSession::editedSource(const json& args,
                                 const std::string& physical) const {
  const std::string bytes = currentContent(physical);
  const std::vector<uint32_t> starts = lineStarts(bytes);
  int64_t start = args.value("start", int64_t{0});
  int64_t end = args.value("end", static_cast<int64_t>(bytes.size()));
  if (args.contains("line")) {
    const int64_t l0 = args["line"].get<int64_t>();
    const int64_t l1 = args.value("end_line", l0);
    if (l0 < 1 || l0 > static_cast<int64_t>(starts.size()))
      throw ToolError{"line out of the file"};
    start = starts[l0 - 1];
    end = l1 < static_cast<int64_t>(starts.size())
              ? starts[l1]
              : static_cast<int64_t>(bytes.size());
  }
  if (start < 0 || end < start || end > static_cast<int64_t>(bytes.size()))
    throw ToolError{"range out of the file"};
  json out;
  out["file"] = relName(physical);
  out["at"] = lineColText(starts, static_cast<uint32_t>(start)) + "-" +
              lineColText(starts, static_cast<uint32_t>(end));
  out["bytes"] = {start, end};
  out["edited"] = true;
  out["content_hash"] = fnv1a64(bytes);
  const size_t max = args.value("max_bytes", 16384);
  std::string text = bytes.substr(start, end - start);
  if (text.size() > max) {
    text.resize(max);
    out["truncated"] = true;
  }
  out["text"] = std::move(text);
  return withRevision(std::move(out));
}

std::vector<Edit> DesignSession::parseEdits(
    const json& args, json& conflicts,
    std::map<std::string, std::string>& after) const {
  if (!args.contains("edits") || !args["edits"].is_array() ||
      args["edits"].empty())
    throw ToolError{
        "'edits' is required: [{file, start, end | line, col, end_line, "
        "end_col, text, expected_hash}]"};
  std::vector<Edit> edits;
  std::map<std::string, std::string> before;
  int index = 0;
  for (const json& e : args["edits"]) {
    const int i = index++;
    auto conflict = [&](const std::string& why) {
      conflicts.push_back({{"edit", i}, {"error", why}});
    };
    const std::string name = e.value("file", "");
    const source_file* f = fileByName(name);
    if (f == nullptr) {
      conflict("no file '" + name + "' in the design");
      continue;
    }
    if (f->VpiSynthetic()) {
      conflict(name + " is generated by Surelog, not a source file");
      continue;
    }
    const std::string physical = physicalOf(f);
    if (before.count(physical) == 0)
      before[physical] = currentContent(physical);
    const std::string& bytes = before[physical];
    const std::string hash = fnv1a64(bytes);
    const std::string want = e.value("expected_hash", "");
    if (want.empty()) {
      conflict("'expected_hash' is required (the file's content_hash)");
      continue;
    }
    if (want != hash) {
      std::string why = "stale: " + relName(physical);
      why += " has content hash " + hash;
      why += ", the edit expects " + want;
      conflict(why);
      continue;
    }
    if (!e.contains("text") || !e["text"].is_string()) {
      conflict("'text' (the replacement) is required");
      continue;
    }
    Edit ed;
    ed.file = physical;
    ed.text = e["text"].get<std::string>();
    int64_t s = -1, t = -1;
    if (e.contains("start")) {
      s = e["start"].get<int64_t>();
      t = e.value("end", s);
    } else if (e.contains("line")) {
      const std::vector<uint32_t> st = lineStarts(bytes);
      auto at = [&](int64_t line, int64_t col) -> int64_t {
        if (line < 1 || line > static_cast<int64_t>(st.size())) return -1;
        return st[line - 1] + std::max<int64_t>(col, 1) - 1;
      };
      s = at(e["line"].get<int64_t>(), e.value("col", 1));
      t = at(e.value("end_line", e["line"].get<int64_t>()),
             e.value("end_col", e.value("col", 1)));
    } else {
      conflict("give a range: start / end bytes, or line / col");
      continue;
    }
    if (s < 0 || t < s || t > static_cast<int64_t>(bytes.size())) {
      conflict("range [" + std::to_string(s) + ", " + std::to_string(t) +
               ") is outside " + relName(physical) + " (" +
               std::to_string(bytes.size()) + " bytes)");
      continue;
    }
    ed.start = static_cast<uint32_t>(s);
    ed.end = static_cast<uint32_t>(t);
    edits.push_back(std::move(ed));
  }
  std::stable_sort(
      edits.begin(), edits.end(), [](const Edit& a, const Edit& b) {
        return a.file != b.file ? a.file < b.file : a.start < b.start;
      });
  for (size_t i = 1; i < edits.size(); ++i) {
    const Edit& a = edits[i - 1];
    const Edit& b = edits[i];
    if (a.file != b.file) continue;
    if (b.start < a.end || (a.start == b.start && a.start == a.end))
      conflicts.push_back({{"error", "overlapping edits in " + relName(a.file) +
                                         ": [" + std::to_string(a.start) +
                                         ", " + std::to_string(a.end) +
                                         ") and [" + std::to_string(b.start) +
                                         ", " + std::to_string(b.end) + ")"}});
  }
  if (!conflicts.empty()) return edits;
  for (const auto& [file, bytes] : before) {
    std::string out = bytes;
    for (auto it = edits.rbegin(); it != edits.rend(); ++it)
      if (it->file == file)
        out.replace(it->start, it->end - it->start, it->text);
    after[file] = std::move(out);
  }
  return edits;
}

// What an edit touches: the constructs around it, the definition it is in
// and every instance of it, the instantiation it is in, preprocessor
// regions, and the units that depend on it.
json DesignSession::impactOf(const Edit& e) const {
  json j;
  const Revision& r = rev();
  auto ft = r.files.find(e.file);
  if (ft == r.files.end()) return j;
  const source_file* f = ft->second;
  if (m_dirty.count(e.file) != 0) {
    j["note"] =
        "the file has edits not yet recompiled: impact is not analyzed; "
        "recompile first";
    return j;
  }
  const bool vhdl = f->VpiLanguage() == vpiVhdlLanguage;
  // The nodes containing the whole edit, outermost first.
  std::vector<const source_node*> chain;
  std::function<void(const VectorOfsource_node*)> walk =
      [&](const VectorOfsource_node* v) {
        if (v == nullptr) return;
        for (const source_node* n : *v) {
          const bool inside = n->VpiStartOffset() <= e.start &&
                              e.end <= n->VpiEndOffset() &&
                              (e.start < n->VpiEndOffset() ||
                               n->VpiStartOffset() == n->VpiEndOffset());
          if (inside) {
            chain.push_back(n);
            walk(n->Source_nodes());
            return;
          }
        }
      };
  walk(f->Source_nodes());
  json context = json::array();
  for (auto it = chain.rbegin(); it != chain.rend(); ++it)
    context.push_back(
        nodeKindName((*it)->VpiSourceKind()) +
        ((*it)->VpiName().empty() ? "" : " " + std::string((*it)->VpiName())));
  j["context"] = std::move(context);
  const source_node* unit = chain.empty() ? nullptr : chain.front();
  if (unit == nullptr) {
    j["unit"] = nullptr;
    j["note"] =
        "outside every design unit (comments, directives, context "
        "clauses)";
  } else {
    // The definition the edited text belongs to.
    std::string def(unit->VpiName());
    const int k = unit->VpiSourceKind();
    if (k == vpiSrcVhdlArchitecture)
      forEach<source_node>(unit->Source_nodes(), [&](source_node* c) {
        if (c->VpiSourceKind() == vpiSrcReference && def == unit->VpiName())
          def = std::string(c->VpiName());
      });
    j["unit"] = {{"kind", nodeKindName(k)},
                 {"name", std::string(unit->VpiName())},
                 {"language", vhdl ? "VHDL" : "SV"}};
    if (k == vpiSrcVhdlArchitecture) j["unit"]["entity"] = def;
    // Instances of that definition (with that architecture for VHDL).
    json insts = json::array();
    size_t count = 0;
    for (const InstNode& n : r.nodes) {
      const auto* i = any_cast<const UHDM::instance*>(n.obj);
      if (i == nullptr || lower(stripLib(i->VpiDefName())) != lower(def))
        continue;
      if (k == vpiSrcVhdlArchitecture) {
        const auto* m = any_cast<const module_inst*>(n.obj);
        if (m == nullptr ||
            lower(m->VpiArchitectureName()) != lower(unit->VpiName()))
          continue;
      }
      if (count++ < 20) insts.push_back(n.path);
    }
    j["definition_instances"] = std::move(insts);
    j["definition_instance_count"] = count;
    // Inside an instantiation: the instances written by this text.
    const source_node* instNode = nullptr;
    for (const source_node* n : chain)
      if (n->VpiSourceKind() == vpiSrcSvInstance ||
          n->VpiSourceKind() == vpiSrcSvInstantiation ||
          n->VpiSourceKind() == vpiSrcVhdlInstance)
        instNode = n;
    bool inInstantiation = false;
    if (instNode != nullptr) {
      inInstantiation = true;
      if (r.byInstanceNode.empty())
        for (const InstNode& x : r.nodes)
          if (const source_node* sn = instanceNode(&x))
            r.byInstanceNode[sn].push_back(&x);
      json written = json::array();
      for (const auto& [sn, list] : r.byInstanceNode) {
        // The instance node itself, or one inside the instantiation.
        if (sn->Source_file() != f ||
            sn->VpiStartOffset() < instNode->VpiStartOffset() ||
            sn->VpiEndOffset() > instNode->VpiEndOffset())
          continue;
        for (const InstNode* x : list) written.push_back(x->path);
      }
      j["instantiation_of"] = written;
      if (written.size() > 1)
        j["warning"] =
            "this instantiation text is shared by " +
            std::to_string(written.size()) +
            " instances (a generate loop or a multi-instance statement): "
            "the edit changes all of them";
    }
    if (!inInstantiation && count > 1)
      j["warning"] = "the edit is in the definition of " + def +
                     ", shared by " + std::to_string(count) + " instances";
    // Units that depend on a package.
    if (k == vpiSrcVhdlPackage || k == vpiSrcVhdlPackageBody ||
        k == vpiSrcSvPackage) {
      json users = json::array();
      const std::string pkg = lower(unit->VpiName());
      for (const auto& [path, uf] : r.files) {
        forEach<source_node>(uf->Source_nodes(), [&](source_node* top) {
          bool uses = false;
          std::function<void(const source_node*)> scan =
              [&](const source_node* n) {
                if ((n->VpiSourceKind() == vpiSrcVhdlUseClause ||
                     n->VpiSourceKind() == vpiSrcSvImport) &&
                    lower(n->VpiName()).find(pkg) != std::string::npos)
                  uses = true;
                forEach<source_node>(n->Source_nodes(), scan);
              };
          scan(top);
          if (uses && top != unit)
            users.push_back({{"unit", std::string(top->VpiName())},
                             {"file", relName(path)}});
        });
      }
      j["dependent_units"] = std::move(users);
    }
  }
  // Preprocessor regions the edit overlaps.
  json regions = json::array();
  forEach<source_region>(f->Source_regions(), [&](source_region* g) {
    if (g->VpiEndOffset() <= e.start || g->VpiStartOffset() >= e.end) {
      if (!(e.start == e.end && g->VpiStartOffset() < e.start &&
            e.start < g->VpiEndOffset()))
        return;
    }
    json x{{"kind", g->VpiSourceKind() == vpiSrcInactive ? "inactive"
                    : g->VpiSourceKind() == vpiSrcMacroDefinition
                        ? "macro_definition"
                    : g->VpiSourceKind() == vpiSrcFiltered ? "filtered"
                                                           : "directive"},
           {"name", std::string(g->VpiName())}};
    if (g->VpiSourceKind() == vpiSrcMacroDefinition) {
      size_t uses = 0;
      for (const auto& [p, uf] : r.files)
        forEach<source_occurrence>(uf->Source_occurrences(),
                                   [&](source_occurrence* o) {
                                     if (o->Definition() == g) ++uses;
                                   });
      x["expansions"] = uses;
    }
    if (g->VpiSourceKind() == vpiSrcInactive)
      x["note"] = "not compiled in this configuration: no semantic effect";
    regions.push_back(std::move(x));
  });
  if (!regions.empty()) j["regions"] = std::move(regions);
  // A header: the files that include it.
  json includers = json::array();
  for (const auto& [p, uf] : r.files)
    forEach<source_occurrence>(uf->Source_occurrences(),
                               [&](source_occurrence* o) {
                                 if (o->Target_file() == f)
                                   includers.push_back(relName(p));
                               });
  if (!includers.empty()) j["included_by"] = std::move(includers);
  return j;
}

json DesignSession::previewEdit(const json& args) {
  checkRevision(args);
  json conflicts = json::array();
  std::map<std::string, std::string> after;
  const std::vector<Edit> edits = parseEdits(args, conflicts, after);
  json out;
  out["ok"] = conflicts.empty();
  if (!conflicts.empty()) {
    out["conflicts"] = std::move(conflicts);
    return withRevision(std::move(out));
  }
  json files = json::array();
  for (const auto& [file, bytes] : after) {
    std::vector<Edit> mine;
    for (const Edit& e : edits)
      if (e.file == file) mine.push_back(e);
    const std::string before = currentContent(file);
    files.push_back(
        {{"file", relName(file)},
         {"old_hash", fnv1a64(before)},
         {"new_hash", fnv1a64(bytes)},
         {"diff", unifiedDiff(relName(file), before, bytes, mine)}});
  }
  out["files"] = std::move(files);
  json list = json::array();
  for (const Edit& e : edits) {
    const std::string before = currentContent(e.file);
    const std::vector<uint32_t> st = lineStarts(before);
    json x{
        {"file", relName(e.file)},
        {"at", lineColText(st, e.start) + "-" + lineColText(st, e.end)},
        {"bytes", {e.start, e.end}},
        {"old_text",
         clip(std::string_view(before).substr(e.start, e.end - e.start), 400)},
        {"new_text", clip(e.text, 400)}};
    x["impact"] = impactOf(e);
    list.push_back(std::move(x));
  }
  out["edits"] = std::move(list);
  // Every other design file is left byte for byte.
  out["unchanged_files"] = rev().files.size() - after.size();
  return withRevision(std::move(out));
}

json DesignSession::applyEdit(const json& args) {
  checkRevision(args);
  json conflicts = json::array();
  std::map<std::string, std::string> after;
  const std::vector<Edit> edits = parseEdits(args, conflicts, after);
  if (!conflicts.empty())
    throw ToolError{"rejected, nothing was changed: " + conflicts.dump()};
  const bool write = args.value("write", false);
  if (write) {
    // All or nothing: every file goes to a temporary first.
    std::vector<std::pair<fs::path, fs::path>> moves;
    std::string failure;
    for (const auto& [file, bytes] : after) {
      const fs::path tmp = fs::path(file + ".surelog-mcp.tmp");
      std::ofstream o(tmp, std::ios::binary);
      o.write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
      o.close();
      if (!o) {
        failure = "cannot write " + tmp.string();
        break;
      }
      moves.emplace_back(tmp, fs::path(file));
    }
    if (!failure.empty()) {
      std::error_code ec;
      for (const auto& [tmp, dst] : moves) fs::remove(tmp, ec);
      throw ToolError{"rejected, nothing was changed: " + failure};
    }
    for (const auto& [tmp, dst] : moves) {
      std::error_code ec;
      fs::rename(tmp, dst, ec);
      if (ec)
        throw ToolError{"writing " + dst.string() + " failed after " +
                        "the edit was accepted: " + ec.message()};
    }
  }
  json files = json::array();
  for (auto& [file, bytes] : after) {
    files.push_back({{"file", relName(file)},
                     {"new_hash", fnv1a64(bytes)},
                     {"written", write}});
    m_overlay[file] = std::move(bytes);
    m_dirty.insert(file);
  }
  json out;
  out["applied"] = edits.size();
  out["files"] = std::move(files);
  out["next"] =
      "call recompile to analyze the edited design; until then, queries "
      "answer from revision r" +
      std::to_string(rev().id);
  return withRevision(std::move(out));
}

Snapshot DesignSession::snapshot() const {
  Snapshot s;
  for (const InstNode& n : rev().nodes) {
    InstSnapshot x;
    const json sum = nodeSummary(&n, false);
    x.definition = sum.value("definition", n.kind);
    x.language = sum.value("language", "");
    x.library = sum.value("library", "");
    x.architecture = sum.value("architecture", "");
    for (const json& p : paramsOf(&n))
      x.params[p["name"].get<std::string>()] = p.value("value", "");
    for (const json& p : portsOf(&n, 100000)) {
      json q;
      if (p.contains("bounds")) q["bounds"] = p["bounds"].value("text", "");
      if (p.contains("connection")) {
        q["actual"] = p["connection"].value("actual", "");
        q["bound_to"] = p["connection"].value("bound_to", "");
      }
      x.ports[p["name"].get<std::string>()] = std::move(q);
    }
    s.emplace(n.path, std::move(x));
  }
  return s;
}

json DesignSession::diffSnapshots(const Snapshot& before,
                                  const Snapshot& after) const {
  json added = json::array(), removed = json::array(), changed = json::array();
  size_t unchanged = 0;
  for (const auto& [path, b] : before)
    if (after.count(path) == 0) removed.push_back(path);
  for (const auto& [path, a] : after) {
    auto it = before.find(path);
    if (it == before.end()) {
      added.push_back(path);
      continue;
    }
    const InstSnapshot& b = it->second;
    json c;
    c["path"] = path;
    auto field = [&](const char* name, const std::string& x,
                     const std::string& y) {
      if (x != y) c[name] = {x, y};
    };
    field("definition", b.definition, a.definition);
    field("language", b.language, a.language);
    field("library", b.library, a.library);
    field("architecture", b.architecture, a.architecture);
    json params;
    for (const auto& [k, v] : a.params) {
      auto pt = b.params.find(k);
      if (pt == b.params.end())
        params[k] = {nullptr, v};
      else if (pt->second != v)
        params[k] = {pt->second, v};
    }
    for (const auto& [k, v] : b.params)
      if (a.params.count(k) == 0) params[k] = {v, nullptr};
    if (!params.is_null()) c["parameters"] = std::move(params);
    json ports;
    for (const auto& [k, v] : a.ports) {
      auto pt = b.ports.find(k);
      if (pt == b.ports.end()) {
        ports[k] = {{"added", v}};
        continue;
      }
      json d;
      for (const char* f : {"bounds", "actual", "bound_to"}) {
        const std::string x = pt->second.value(f, "");
        const std::string y = v.value(f, "");
        if (x != y) d[f] = {x, y};
      }
      if (!d.is_null()) ports[k] = std::move(d);
    }
    for (const auto& [k, v] : b.ports)
      if (a.ports.count(k) == 0) ports[k] = {{"removed", v}};
    if (!ports.is_null()) c["ports"] = std::move(ports);
    if (c.size() == 1)
      ++unchanged;
    else
      changed.push_back(std::move(c));
  }
  return {{"instances_added", std::move(added)},
          {"instances_removed", std::move(removed)},
          {"instances_changed", std::move(changed)},
          {"instances_unchanged", unchanged}};
}

json DesignSession::recompile(const json& args) {
  checkRevision(args);
  const int oldId = rev().id;
  const double oldSeconds = rev().seconds;
  const Snapshot before = snapshot();
  const std::set<std::string> edited = m_dirty;
  // The old compiler goes first: two live compilations would double the
  // memory, and nothing of the old one is used past the snapshot.
  m_rev.reset();
  double seconds = 0;
  m_rev = compile(&seconds);
  m_dirty.clear();
  json out;
  out["previous_revision"] = "r" + std::to_string(oldId);
  out["stale"] = "paths, spans and hashes from r" + std::to_string(oldId) +
                 " are stale: query again";
  json files = json::array();
  for (const std::string& f : edited) files.push_back(relName(f));
  out["edited_files"] = std::move(files);
  out["diagnostics"] = diagnosticCounts();
  if (m_rev->design == nullptr)
    out["note"] = "no design was produced: see the diagnostics tool";
  out["changes"] = diffSnapshots(before, snapshot());
  json timing;
  timing["seconds"] = seconds;
  timing["previous_compile_seconds"] = oldSeconds;
  timing["first_compile_seconds"] = m_firstSeconds;
  timing["mode"] = "full";
  timing["reused"] = {"the server process (no start-up)",
                      "edited files are read from memory"};
  timing["not_reused"] =
      "everything else: -sourceview records the source while files are "
      "preprocessed and parsed, so it turns Surelog's parse cache off; every "
      "file is parsed again, the precompiled IEEE library is restored "
      "again, and the design is elaborated whole";
  if (args.value("measure_cold", false)) {
    // A cold reference: a fresh surelog process on the same command line.
    // It reads the files on disk, so edits held only in memory are not in
    // it (the result says so).
    auto quote = [](const std::string& a) {
      std::string q = "'";
      for (const char c : a)
        q += c == '\'' ? std::string("'\\''") : std::string(1, c);
      return q + "'";
    };
    std::error_code ec;
    // The program path the platform reports: /proc/self/exe is Linux's
    // only, and on macOS there was no cold reference.
    const fs::path self = FileSystem::getProgramPath();
    const fs::path exe =
        self.empty() ? fs::path() : self.parent_path() / "surelog";
    if (!exe.empty() && fs::exists(exe, ec)) {
      std::string cmd =
          "cd " + quote(m_cwd.string()) + " && " + quote(exe.string());
      for (const std::string& a : m_args) cmd += " " + quote(a);
      cmd += " -parse -elabuhdm -sourceview -nouhdm -nostdout -o " +
             quote((m_outDir / "cold").string()) + " > /dev/null 2>&1";
      bool unwritten = false;
      for (const auto& [f, bytes] : m_overlay) {
        std::ifstream in(f, std::ios::binary);
        std::ostringstream ss;
        ss << in.rdbuf();
        if (ss.str() != bytes) unwritten = true;
      }
      const auto t0 = std::chrono::steady_clock::now();
      const int rc = std::system(cmd.c_str());
      const auto t1 = std::chrono::steady_clock::now();
      timing["cold_process_seconds"] =
          std::chrono::duration<double>(t1 - t0).count();
      timing["cold_process_status"] = rc;
      if (unwritten)
        timing["cold_note"] =
            "edits held in memory only: the cold process compiled the files "
            "on disk, the same work on the pre-edit bytes";
    } else {
      timing["cold_note"] = "no surelog binary next to surelog-mcp";
    }
  }
  out["timing"] = std::move(timing);
  return withRevision(std::move(out));
}

}  // namespace SURELOG::mcp
