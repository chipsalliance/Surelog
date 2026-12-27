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

/*
 * File:   FoldedModelCheck.cpp
 *
 * A module definition (uhdmallModules) should hold what its elaborated
 * instances (uhdmtopModules) hold, apart from what elaboration computes:
 * a tool that reads the definitions, such as -sv2vhd, otherwise sees
 * less than the source says.  Each kind is checked by object name, at the
 * level of the module (not in its generate scopes).
 */

#include "Surelog/DesignCompile/FoldedModelCheck.h"

#include <uhdm/UhdmListener.h>
#include <uhdm/uhdm.h>

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "Surelog/Common/FileSystem.h"
#include "Surelog/Common/PathId.h"
#include "Surelog/ErrorReporting/Error.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/ErrorReporting/Location.h"
#include "Surelog/SourceCompile/SymbolTable.h"

namespace SURELOG {

using namespace UHDM;  // NOLINT

namespace {

const char* const kArray = "unpacked dimension";
const char* const kNetDeclAssign = "net declaration assignment";
const char* const kVarInit = "variable initializer";
const char* const kSigned = "signedness";
const char* const kContAssign = "continuous assignment";
const char* const kPrimitive = "primitive";
const char* const kModuleArray = "instance array";
const char* const kParamOverride = "parameter override";
const char* const kPortInit = "port initial value";
const char* const kUnboundGen = "unbound reference in a generate scope";
const char* const kUnboundParam = "unbound reference to a parameter";
const char* const kUnboundHier = "unbound hierarchical reference";
const char* const kUnbound = "unbound reference";
const char* const kRangeWidth = "range width";

const typespec* actualTs(const ref_typespec* r) {
  return r ? r->Actual_typespec() : nullptr;
}

const typespec* typespecOf(const any* o) {
  if (const nets* n = any_cast<const nets*>(o)) return actualTs(n->Typespec());
  if (const variables* v = any_cast<const variables*>(o))
    return actualTs(v->Typespec());
  if (const port* p = any_cast<const port*>(o)) return actualTs(p->Typespec());
  return nullptr;
}

bool isArray(const any* o) {
  if (o->UhdmType() == uhdmarray_net || o->UhdmType() == uhdmarray_var)
    return true;
  return any_cast<const array_typespec*>(typespecOf(o)) != nullptr;
}

bool isSigned(const any* o) {
  if (const logic_net* n = any_cast<const logic_net*>(o))
    if (n->VpiSigned()) return true;
  if (const logic_var* v = any_cast<const logic_var*>(o))
    if (v->VpiSigned()) return true;
  const typespec* ts = typespecOf(o);
  if (const array_typespec* a = any_cast<const array_typespec*>(ts))
    ts = actualTs(a->Elem_typespec());
  if (const logic_typespec* t = any_cast<const logic_typespec*>(ts))
    return t->VpiSigned();
  if (const bit_typespec* t = any_cast<const bit_typespec*>(ts))
    return t->VpiSigned();
  if (const int_typespec* t = any_cast<const int_typespec*>(ts))
    return t->VpiSigned();
  if (const integer_typespec* t = any_cast<const integer_typespec*>(ts))
    return t->VpiSigned();
  return false;
}

bool constInt(const any* e, int64_t& v) {
  const constant* c = any_cast<const constant*>(e);
  if (c == nullptr) return false;
  const std::string_view s = c->VpiValue();
  const size_t colon = s.find(':');
  if (colon == std::string_view::npos) return false;
  const std::string_view kind = s.substr(0, colon);
  if (kind != "UINT" && kind != "INT") return false;
  const std::string digits(s.substr(colon + 1));
  if (digits.empty()) return false;
  char* end = nullptr;
  v = std::strtoll(digits.c_str(), &end, 10);
  return end != nullptr && *end == '\0';
}

// The packed width of a vector of bits whose ranges are constant; -1 when
// it is not one.
// The width of a vector typespec, its packed element's included
// (`reg8_t [0:3]`); -1 when not constant.
int64_t tsWidth(const typespec* ts) {
  const VectorOfrange* ranges = nullptr;
  int64_t w = 1;
  if (const logic_typespec* t = any_cast<const logic_typespec*>(ts)) {
    ranges = t->Ranges();
    if (const typespec* e = actualTs(t->Elem_typespec())) {
      w = tsWidth(e);
      if (w < 0) return -1;
      if (ranges == nullptr || ranges->empty()) return w;
    }
  } else if (const bit_typespec* t = any_cast<const bit_typespec*>(ts)) {
    ranges = t->Ranges();
  }
  if (ranges == nullptr || ranges->empty()) return -1;
  for (const range* r : *ranges) {
    int64_t l = 0;
    int64_t h = 0;
    if (!constInt(r->Left_expr(), l) || !constInt(r->Right_expr(), h))
      return -1;
    w *= (l > h ? l - h : h - l) + 1;
  }
  return w;
}

int64_t constWidth(const any* o) { return tsWidth(typespecOf(o)); }

bool isNetType(int t) {
  switch (t) {
    case vpiWire:
    case vpiWand:
    case vpiWor:
    case vpiTri:
    case vpiTri0:
    case vpiTri1:
    case vpiTriReg:
    case vpiTriAnd:
    case vpiTriOr:
    case vpiUwire:
      return true;
    default:
      return false;
  }
}

template <typename T>
size_t sizeOf(const T* v) {
  return v ? v->size() : 0;
}

// `c` of the instance `c[1]` of an array of instances.
std::string baseName(std::string_view n) {
  return std::string(n.substr(0, n.find('[')));
}

// What a module (a definition or an instance) holds at its own level.
struct Level {
  std::map<std::string, const any*> objs;  // nets, variables, ports
  std::set<std::string> arrays;
  std::set<std::string> inits;  // a net declaration assignment or an Expr
  std::set<std::string> signedObjs;
  std::map<std::string, int64_t> widths;
  size_t contAssigns = 0;  // not net declaration assignments
  size_t primitives = 0;
  size_t moduleArrays = 0;
};

Level levelOf(const module_inst* m) {
  Level l;
  auto obj = [&](const any* o) {
    const std::string n(o->VpiName());
    if (n.empty()) return;
    if (!l.objs.emplace(n, o).second && o->UhdmType() == uhdmport) {
      // The net of an ANSI port of a definition has no typespec: the port
      // holds it.  The port's type is the one compared, in a definition
      // and in an instance alike.
      if (typespecOf(o) == nullptr) return;
      if (isArray(o)) l.arrays.insert(n);
      if (isSigned(o)) l.signedObjs.insert(n);
      const int64_t w = constWidth(o);
      if (w >= 0) l.widths[n] = w;
      return;
    }
    if (isArray(o)) l.arrays.insert(n);
    if (isSigned(o)) l.signedObjs.insert(n);
    const int64_t w = constWidth(o);
    if (w >= 0) l.widths.emplace(n, w);
  };
  if (m->Nets())
    for (const nets* n : *m->Nets()) {
      obj(n);
      if (n->Expr()) l.inits.insert(std::string(n->VpiName()));
    }
  if (m->Array_nets())
    for (const array_net* n : *m->Array_nets()) obj(n);
  if (m->Variables())
    for (const variables* v : *m->Variables()) {
      obj(v);
      if (v->Expr()) l.inits.insert(std::string(v->VpiName()));
    }
  if (m->Ports())
    for (const port* p : *m->Ports()) obj(p);
  if (m->Cont_assigns())
    for (const cont_assign* ca : *m->Cont_assigns()) {
      if (!ca->VpiNetDeclAssign()) {
        l.contAssigns++;
        continue;
      }
      if (const any* lhs = ca->Lhs())
        l.inits.insert(std::string(lhs->VpiName()));
    }
  l.primitives = sizeOf(m->Primitives()) + sizeOf(m->Primitive_arrays());
  // A definition holds an array of instances as a module_array, an
  // instance as the modules of its elements, `c[0]`, `c[1]`.
  l.moduleArrays = sizeOf(m->Module_arrays());
  if (m->Modules()) {
    std::set<std::string> bases;
    for (const module_inst* c : *m->Modules())
      if (c->VpiName().find('[') != std::string_view::npos)
        bases.insert(baseName(c->VpiName()));
    l.moduleArrays = std::max(l.moduleArrays, bases.size());
  }
  return l;
}

void collectInstances(
    const module_inst* m,
    std::map<std::string, std::vector<const module_inst*>>& byDef) {
  byDef[std::string(m->VpiDefName())].push_back(m);
  if (m->Modules())
    for (const module_inst* c : *m->Modules()) collectInstances(c, byDef);
  if (m->Module_arrays())
    for (const module_array* a : *m->Module_arrays())
      if (a->Modules())
        for (const module_inst* c : *a->Modules()) collectInstances(c, byDef);
  if (m->Gen_scope_arrays())
    for (const gen_scope_array* g : *m->Gen_scope_arrays())
      if (g->Gen_scopes())
        for (const gen_scope* s : *g->Gen_scopes())
          if (s->Modules())
            for (const module_inst* c : *s->Modules())
              collectInstances(c, byDef);
}

// The references of the definitions that are bound to no object, and the
// instances the definitions hold.
class UnboundRefs final : public UhdmListener {
 public:
  explicit UnboundRefs(const std::set<const any*>& defs) : m_defs(defs) {}
  void enterRef_obj(const ref_obj* const object) final {
    if (object->Actual_group() != nullptr) return;
    // A hierarchical path is one reference, unbound when its first name
    // is: the names after it are members, bound through it.
    const any* ref = object;
    if (const hier_path* hp = any_cast<const hier_path*>(object->VpiParent())) {
      if (hp->Path_elems() == nullptr || hp->Path_elems()->empty() ||
          hp->Path_elems()->front() != object)
        return;
      ref = hp;
    }
    bool inGen = false;
    for (const any* p = ref->VpiParent(); p != nullptr; p = p->VpiParent()) {
      switch (p->UhdmType()) {
        case uhdmgen_scope:
        case uhdmgen_scope_array:
        case uhdmgen_if:
        case uhdmgen_if_else:
        case uhdmgen_case:
        case uhdmgen_for:
        case uhdmgen_region:
          inGen = true;
          break;
        default:
          break;
      }
      if (p->UhdmType() != uhdmmodule_inst) continue;
      if (m_defs.count(p)) m_found[p].push_back({ref, inGen});
      return;
    }
  }
  // The instances of a definition, in its generate statements too, by name:
  // whether one holds parameter overrides.
  void enterRef_module(const ref_module* const object) final {
    instance(object, sizeOf(object->Param_assigns()) != 0);
  }
  void enterModule_array(const module_array* const object) final {
    instance(object, sizeOf(object->Param_assigns()) != 0);
  }
  std::map<const any*, std::vector<std::pair<const any*, bool>>> m_found;
  std::map<const any*, std::map<std::string, bool>> m_overrides;

 private:
  void instance(const any* object, bool overrides) {
    for (const any* p = object->VpiParent(); p != nullptr; p = p->VpiParent())
      if (p->UhdmType() == uhdmmodule_inst) {
        if (m_defs.count(p))
          m_overrides[p][std::string(object->VpiName())] |= overrides;
        return;
      }
  }
  const std::set<const any*>& m_defs;
};

}  // namespace

const std::vector<std::string>& foldedCheckKinds() {
  static const std::vector<std::string> kinds = {
      kArray,        kNetDeclAssign, kVarInit,     kPortInit,      kSigned,
      kContAssign,   kPrimitive,     kModuleArray, kParamOverride, kUnboundGen,
      kUnboundParam, kUnboundHier,   kUnbound,     kRangeWidth};
  return kinds;
}

std::vector<FoldedMismatch> checkFoldedModel(const design* d) {
  std::vector<FoldedMismatch> out;
  if (d == nullptr || d->AllModules() == nullptr) return out;
  std::map<std::string, std::vector<const module_inst*>> byDef;
  if (d->TopModules())
    for (const module_inst* m : *d->TopModules()) collectInstances(m, byDef);
  std::set<const any*> defs;
  for (const module_inst* def : *d->AllModules())
    if (def->VpiLanguage() != vpiVhdlLanguage) defs.insert(def);
  UnboundRefs unbound(defs);
  for (const module_inst* def : *d->AllModules())
    if (defs.count(def)) unbound.listenAny(def);

  for (const module_inst* def : *d->AllModules()) {
    if (!defs.count(def)) continue;
    const auto it = byDef.find(std::string(def->VpiDefName()));
    std::set<std::pair<std::string, std::string>> seen;
    auto add = [&](const char* kind, const any* at, const std::string& what) {
      if (!seen.emplace(kind, what).second) return;
      out.push_back({kind, at, what});
    };
    const auto ub = unbound.m_found.find(def);
    if (ub != unbound.m_found.end())
      for (const auto& [r, inGen] : ub->second) {
        const std::string n(r->VpiName());
        bool param = false;
        if (def->Parameters())
          for (const any* p : *def->Parameters())
            param = param || p->VpiName() == n;
        const bool hier = r->UhdmType() == uhdmhier_path;
        add(inGen   ? kUnboundGen
            : param ? kUnboundParam
            : hier  ? kUnboundHier
                    : kUnbound,
            r, n);
      }
    if (it == byDef.end()) continue;
    const Level f = levelOf(def);
    auto at = [&](const std::string& n, const any* elab) -> const any* {
      const auto o = f.objs.find(n);
      return o != f.objs.end() ? o->second : elab;
    };
    for (const module_inst* m : it->second) {
      const Level e = levelOf(m);
      for (const std::string& n : e.arrays)
        if (!f.arrays.count(n)) add(kArray, at(n, e.objs.at(n)), n);
      for (const std::string& n : e.inits) {
        if (f.inits.count(n)) continue;
        const auto o = f.objs.find(n);
        if (o == f.objs.end()) continue;  // not declared at this level
        bool net = false;
        if (const nets* fn = any_cast<const nets*>(o->second))
          net = isNetType(fn->VpiNetType());
        bool isPort = false;
        if (def->Ports())
          for (const port* p : *def->Ports())
            isPort = isPort || p->VpiName() == n;
        add(isPort ? kPortInit : net ? kNetDeclAssign : kVarInit, o->second, n);
      }
      for (const std::string& n : e.signedObjs)
        if (!f.signedObjs.count(n) && f.objs.count(n))
          add(kSigned, f.objs.at(n), n);
      for (const auto& [n, w] : e.widths) {
        const auto fw = f.widths.find(n);
        if (fw != f.widths.end() && fw->second != w)
          add(kRangeWidth, at(n, nullptr), n);
      }
      if (e.contAssigns > f.contAssigns) add(kContAssign, def, "");
      if (e.primitives > f.primitives) add(kPrimitive, def, "");
      if (e.moduleArrays > f.moduleArrays) add(kModuleArray, def, "");
      if (m->Modules())
        for (const module_inst* c : *m->Modules()) {
          bool overridden = false;
          if (c->Param_assigns())
            for (const param_assign* pa : *c->Param_assigns())
              overridden = overridden || pa->VpiOverriden();
          if (!overridden) continue;
          const std::string n = baseName(c->VpiName());
          const ref_module* rm = nullptr;
          if (def->Ref_modules())
            for (const ref_module* r : *def->Ref_modules())
              if (r->VpiName() == n) rm = r;
          bool held = false;
          if (const auto ov = unbound.m_overrides.find(def);
              ov != unbound.m_overrides.end())
            if (const auto h = ov->second.find(n); h != ov->second.end())
              held = h->second;
          if (!held)
            add(kParamOverride, rm ? static_cast<const any*>(rm) : def, n);
        }
    }
  }
  return out;
}

void reportFoldedModel(ErrorContainer* errors, SymbolTable* symbols,
                       const PLI_UINT32* h) {
  if (h == nullptr) return;
  const design* d = (const design*)((const uhdm_handle*)h)->object;
  FileSystem* const fileSystem = FileSystem::getInstance();
  std::map<std::string, size_t> counts;
  for (const FoldedMismatch& fm : checkFoldedModel(d)) {
    counts[fm.kind]++;
    std::string text = fm.kind;
    if (!fm.what.empty()) text += " of \"" + fm.what + "\"";
    PathId file;
    uint32_t line = 0;
    uint32_t col = 0;
    if (fm.at) {
      file = fileSystem->toPathId(fm.at->VpiFile(), symbols);
      line = fm.at->VpiLineNo();
      col = fm.at->VpiColumnNo();
    }
    Location loc(file, line, col, symbols->registerSymbol(text));
    Error err(ErrorDefinition::UHDM_FOLDED_MISMATCH, loc);
    errors->addError(err);
  }
  for (const std::string& k : foldedCheckKinds()) {
    const auto c = counts.find(k);
    const std::string text =
        k + ": " + std::to_string(c == counts.end() ? 0 : c->second);
    Location loc(symbols->registerSymbol(text));
    Error err(ErrorDefinition::UHDM_FOLDED_SUMMARY, loc);
    errors->addError(err);
  }
}

}  // namespace SURELOG
