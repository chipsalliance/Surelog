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
 * File:   SvToVhdl.cpp
 *
 * SystemVerilog -> VHDL-2008, from the UHDM definitions of the modules.
 *
 * The SystemVerilog meaning is kept, where VHDL differs:
 * - a SystemVerilog expression is sized by its context: each operand of
 *   an operator whose width its context gives (+ - * / % & | ^ ~ ?: <<)
 *   is extended or cut to the width of the context, the assigned target
 *   or the widest operand of a relation, before the operation (numeric_std
 *   `unsigned` of that length); a relation, a reduction and a logical
 *   operator are one bit;
 * - an unsized decimal literal and a parameter are 32-bit integers: an
 *   expression of them only is computed as a VHDL integer;
 * - the blocking assignments of a combinational process are to variables,
 *   which the process copies to their signals at its end, so that a read
 *   after a write sees the new value;
 * - a division by zero and a read beyond a vector give X, a write beyond a
 *   vector does nothing (functions of sv2vhd_pkg);
 * - a clocked process is the template of an always_ff: an edge, and at
 *   most one asynchronous reset tested first;
 * - an operand is sign-extended to the width of its context when the
 *   context is signed (every operand of it is), and the relations, the
 *   division, the remainder and >>> of signed operands are signed;
 * - a 2-state object (bit, int, byte, ...) starts at 0.
 * A packed structure, union or enumeration of an unsigned base is the
 * vector of its bits, a member a constant slice of it.  A function of the
 * module is a pure function of the architecture, a task a procedure.  A
 * for loop of an int counted by 1 between integer bounds is a VHDL for
 * loop.  4-state literals, the other arrays, unpacked structures,
 * generate, the other loops and everything else are refused for now.
 */

#include "Surelog/Translate/SvToVhdl.h"

#include <uhdm/UhdmListener.h>
#include <uhdm/uhdm.h>
#include <uhdm/uhdm_vpi_user.h>

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iterator>
#include <map>
#include <memory>
#include <optional>
#include <regex>
#include <set>
#include <string>
#include <string_view>
#include <system_error>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

namespace SURELOG {

using namespace UHDM;  // NOLINT

namespace {

std::string lower(std::string_view s) {
  std::string r(s);
  for (char& c : r) c = static_cast<char>(std::tolower((unsigned char)c));
  return r;
}

std::string_view unitName(std::string_view n) {
  if (size_t at = n.find('@'); at != std::string_view::npos)
    return n.substr(at + 1);
  return n;
}

const std::unordered_set<std::string_view>& vhdlKeywords() {
  static const std::unordered_set<std::string_view> k = {
      "abs", "access", "after", "alias", "all", "and", "architecture", "array",
      "assert", "assume", "assume_guarantee", "attribute", "begin", "block",
      "body", "buffer", "bus", "case", "component", "configuration", "constant",
      "context", "cover", "default", "disconnect", "downto", "else", "elsif",
      "end", "entity", "exit", "fairness", "file", "for", "force", "function",
      "generate", "generic", "group", "guarded", "if", "impure", "in",
      "inertial", "inout", "is", "label", "library", "linkage", "literal",
      "loop", "map", "mod", "nand", "new", "next", "nor", "not", "null", "of",
      "on", "open", "or", "others", "out", "package", "parameter", "port",
      "postponed", "private", "procedure", "process", "property", "protected",
      "pure", "range", "record", "register", "reject", "release", "rem",
      "report", "restrict", "restrict_guarantee", "return", "rol", "ror",
      "select", "sequence", "severity", "shared", "signal", "sla", "sll", "sra",
      "srl", "strong", "subtype", "then", "to", "transport", "type",
      "unaffected", "units", "until", "use", "variable", "view", "vmode",
      "vprop", "vunit", "wait", "when", "while", "with", "xnor", "xor",
      // The names the translation declares itself.
      "ieee", "std_logic", "std_logic_vector", "unsigned", "signed", "integer",
      "natural", "boolean", "maximum", "resize", "rising_edge", "falling_edge",
      "to_integer", "to_unsigned", "std", "work"};
  return k;
}

// Whether a name is a basic VHDL identifier: a letter, then letters,
// digits and single underscores, not ending in one.
bool basicIdentifier(std::string_view n) {
  if (n.empty() || !std::isalpha((unsigned char)n[0])) return false;
  for (size_t i = 0; i < n.size(); i++) {
    const char c = n[i];
    if (c == '_') {
      if (i + 1 == n.size() || n[i + 1] == '_') return false;
    } else if (!std::isalnum((unsigned char)c)) {
      return false;
    }
  }
  return true;
}

// A SystemVerilog name as VHDL: itself, or an extended identifier.
std::string vname(std::string_view n) {
  if (basicIdentifier(n) && vhdlKeywords().count(lower(n)) == 0)
    return std::string(n);
  std::string r = "\\";
  for (char c : n) {
    if (c == '\\') r += '\\';
    r += c;
  }
  return r + "\\";
}

}  // namespace

class SvToVhdl::Impl {
 public:
  explicit Impl(const design* d) : m_design(d) {
    if (d->TopModules())
      for (const module_inst* m : *d->TopModules()) collectInsts(m);
  }

  [[noreturn]] static void refuse(const any* at, const std::string& what) {
    throw Refusal{at, what};
  }

  // The instances of a module: its own, then those of its generate
  // statements.
  static std::vector<const ref_module*> allRefs(const module_inst* m) {
    std::vector<const ref_module*> r;
    if (m == nullptr) return r;
    if (m->Ref_modules())
      r.assign(m->Ref_modules()->begin(), m->Ref_modules()->end());
    std::function<void(const any*)> walk = [&](const any* x) {
      if (x == nullptr) return;
      if (const ref_module* rm = any_cast<const ref_module*>(x)) {
        r.push_back(rm);
      } else if (const gen_for* g = any_cast<const gen_for*>(x)) {
        walk(g->VpiStmt());
      } else if (const gen_if_else* ge = any_cast<const gen_if_else*>(x)) {
        walk(ge->VpiStmt());
        walk(ge->VpiElseStmt());
      } else if (const gen_if* gi = any_cast<const gen_if*>(x)) {
        walk(gi->VpiStmt());
      } else if (const gen_region* gr = any_cast<const gen_region*>(x)) {
        walk(gr->VpiStmt());
      } else if (const named_begin* nb = any_cast<const named_begin*>(x)) {
        if (nb->Stmts())
          for (const any* y : *nb->Stmts()) walk(y);
      } else if (const begin* b = any_cast<const begin*>(x)) {
        if (b->Stmts())
          for (const any* y : *b->Stmts()) walk(y);
      }
    };
    if (m->Gen_stmts())
      for (const any* g : *m->Gen_stmts()) walk(g);
    return r;
  }

  std::vector<const any*> unitsOf(const std::filesystem::path& file) const {
    std::vector<const any*> v;
    auto same = [&](std::string_view f) {
      std::error_code ec;
      return std::filesystem::weakly_canonical(std::filesystem::path(f), ec) ==
             file;
    };
    if (m_design->AllModules())
      for (const module_inst* m : *m_design->AllModules())
        if (m->VpiLanguage() != vpiVhdlLanguage && same(m->VpiFile()))
          v.push_back(m);
    std::stable_sort(v.begin(), v.end(), [](const any* a, const any* b) {
      return a->VpiLineNo() < b->VpiLineNo();
    });
    // VHDL analyses an entity before the architecture that instantiates
    // it: a module of the file comes before the modules of the file that
    // instantiate it, the source order kept otherwise.
    std::map<std::string, const any*> byDef;
    for (const any* u : v)
      byDef[plainDef(any_cast<const module_inst*>(u)->VpiDefName())] = u;
    std::vector<const any*> ordered;
    std::set<const any*> done, open;
    std::function<void(const any*)> visit = [&](const any* u) {
      if (done.count(u) || !open.insert(u).second) return;
      const module_inst* m = any_cast<const module_inst*>(u);
      for (const ref_module* rm : allRefs(m))
        if (const auto it = byDef.find(plainDef(rm->VpiDefName()));
            it != byDef.end())
          visit(it->second);
      open.erase(u);
      done.insert(u);
      ordered.push_back(u);
    };
    for (const any* u : v) visit(u);
    std::vector<const any*> ifcs;
    if (m_design->AllInterfaces())
      for (const interface_inst* i : *m_design->AllInterfaces())
        if (same(i->VpiFile())) ifcs.push_back(i);
    std::stable_sort(ifcs.begin(), ifcs.end(), [](const any* a, const any* b) {
      return a->VpiLineNo() < b->VpiLineNo();
    });
    ordered.insert(ordered.begin(), ifcs.begin(), ifcs.end());
    // The packages and the `$unit` functions of the file: before the
    // modules that call them.
    std::vector<const any*> pkgs;
    if (m_design->AllPackages())
      for (const package* p : *m_design->AllPackages())
        if (svPackage(p) && same(p->VpiFile())) pkgs.push_back(p);
    std::stable_sort(pkgs.begin(), pkgs.end(), [](const any* a, const any* b) {
      return a->VpiLineNo() < b->VpiLineNo();
    });
    for (const auto& [f, fs] : unitFns())
      if (f == file) pkgs.insert(pkgs.begin(), fs.front());
    ordered.insert(ordered.begin(), pkgs.begin(), pkgs.end());
    return ordered;
  }

  // A definition's name without its library: `work@m` is m.
  static std::string plainDef(std::string_view n) {
    const size_t at = n.find('@');
    return std::string(at == std::string_view::npos ? n : n.substr(at + 1));
  }

  // What a translation leaves out, each where it was: its object and a
  // description (a concurrent assertion, of no logic).
  using Note = SvToVhdl::Note;
  const std::vector<Note>& notes() const { return m_notes; }
  const std::map<std::filesystem::path, std::set<std::filesystem::path>>&
  unitUses() const {
    return m_unitUses;
  }

  std::string translate(const any* unit) {
    // An interface is flattened into the modules that use it.
    if (const interface_inst* i = any_cast<const interface_inst*>(unit))
      return "-- interface " + plainDef(i->VpiDefName()) +
             ": flattened into the modules that use it, its members their\n"
             "-- signals and ports (<instance>_<member>, <port>_<member>).\n";
    m_notes.clear();
    preparePackages();
    prepareXmrs();
    // A package, or the `$unit` functions of a file.
    if (const auto it = m_pkgOut.find(unit); it != m_pkgOut.end()) {
      if (it->second.refused) throw it->second.r;
      m_notes = it->second.notes;
      return it->second.text;
    }
    const module_inst* m = any_cast<const module_inst*>(unit);
    if (m == nullptr) refuse(unit, "design unit that is not a module");
    try {
      return module_(m);
    } catch (const std::exception& e) {
      // A shape of the model this translation did not foresee.
      refuse(unit,
             std::string("construct of an unexpected form (") + e.what() + ")");
    }
  }

 private:
  std::vector<Note> m_notes;

  // ------------------------------------------- interfaces (flattened)

  // An interface instance or port of the module is flattened: each member
  // of it is a signal or a port of its own, `<name>_<member>`, a net made
  // here standing for it.
  UHDM::Serializer m_ser;
  struct IfcMember {
    std::string raw;           // the member's name
    const any* key = nullptr;  // the net that stands for it
    int dir = 0;  // of a port: its modport's direction of the member
  };
  struct Ifc {
    const port* p = nullptr;  // a port, else an instance
    const interface_inst* def = nullptr;
    std::vector<IfcMember> ms;
  };
  std::map<std::string, Ifc> m_ifcs;  // by the name of the instance or port
  std::map<const any*, int> m_ifcChildWrites;  // instances writing a member
  std::set<std::string> m_ifcFlat;  // the flattened names, lower case

  // The elaborated instances of each interface, of the whole design.
  std::map<std::string, std::vector<const interface_inst*>> m_elabIfcs;
  bool m_elabIfcsDone = false;
  // Of an interface of parameters: their values, the same at each of its
  // instances.
  std::map<std::string, std::map<std::string, int64_t>> m_ifcParams;
  std::map<const interface_inst*,
           std::vector<std::pair<const any*, const typespec*>>>
      m_ifcMembers;

  void walkIfcs(const any* s) {
    auto inst = [&](const UHDM::instance* i) {
      if (const interface_inst* ii = any_cast<const interface_inst*>(i))
        m_elabIfcs[std::string(ii->VpiDefName())].push_back(ii);
      walkIfcs(i);
    };
    auto arrays = [&](const auto* v) {
      if (v)
        for (const instance_array* a : *v)
          if (a->Instances())
            for (const UHDM::instance* i : *a->Instances()) inst(i);
    };
    auto list = [&](const auto* v) {
      if (v)
        for (const UHDM::instance* i : *v) inst(i);
    };
    auto gens = [&](const VectorOfgen_scope_array* v) {
      if (v)
        for (const gen_scope_array* g : *v)
          if (g->Gen_scopes())
            for (const gen_scope* sc : *g->Gen_scopes()) walkIfcs(sc);
    };
    if (const module_inst* m = any_cast<const module_inst*>(s)) {
      // The interface of a port is the instance connected to it, counted
      // where it is declared: the view of it here keeps the defaults of
      // the parameters, not the instance's values (#4988).
      std::set<std::string> ports;
      if (m->Ports())
        for (const port* p : *m->Ports())
          ports.insert(std::string(p->VpiName()));
      if (m->Interfaces())
        for (const interface_inst* i : *m->Interfaces())
          if (!ports.count(std::string(i->VpiName()))) inst(i);
      arrays(m->Interface_arrays());
      list(m->Modules());
      arrays(m->Module_arrays());
      gens(m->Gen_scope_arrays());
    } else if (const gen_scope* g = any_cast<const gen_scope*>(s)) {
      list(g->Interfaces());
      arrays(g->Interface_arrays());
      list(g->Modules());
      arrays(g->Module_arrays());
      gens(g->Gen_scope_arrays());
    } else if (const interface_inst* i = any_cast<const interface_inst*>(s)) {
      list(i->Interfaces());
      gens(i->Gen_scope_arrays());
    }
  }

  // The instances of the interface of definition `d` in the elaborated
  // design.
  const std::vector<const interface_inst*>& elabIfcs(const interface_inst* d) {
    if (!m_elabIfcsDone) {
      m_elabIfcsDone = true;
      if (m_design->TopModules())
        for (const module_inst* m : *m_design->TopModules()) walkIfcs(m);
    }
    static const std::vector<const interface_inst*> none;
    const auto it = m_elabIfcs.find(std::string(d->VpiDefName()));
    return it == m_elabIfcs.end() ? none : it->second;
  }

  const std::map<std::string, int64_t>& ifcParams(const interface_inst* d,
                                                  const any* at) {
    const std::string n = plainDef(d->VpiDefName());
    if (const auto it = m_ifcParams.find(n); it != m_ifcParams.end())
      return it->second;
    const std::vector<const interface_inst*>& elab = elabIfcs(d);
    if (elab.empty())
      refuse(at, "interface of parameters that is not instantiated: " + n);
    // `<what>: <interface>.<parameter>`.
    auto named = [&](const char* what, const std::string& pn) {
      std::string r(what);
      r.append(": ").append(n).append(".").append(pn);
      return r;
    };
    std::map<std::string, int64_t> first;
    bool have = false;
    for (const interface_inst* e : elab) {
      std::map<std::string, int64_t> v;
      if (e->Param_assigns())
        for (const param_assign* pa : *e->Param_assigns()) {
          const std::string pn(pa->Lhs() ? pa->Lhs()->VpiName() : "");
          int64_t x = 0;
          const constant* k = any_cast<const constant*>(pa->Rhs());
          if (any_cast<const parameter*>(pa->Lhs()) == nullptr ||
              k == nullptr || k->VpiValue().find(":-") != std::string::npos ||
              !constEval(k, x))
            refuse(at, named("interface parameter that is not an integer", pn));
          v[pn] = x;
        }
      // Of no assignment: the parameter's value.
      if (e->Parameters())
        for (const any* x : *e->Parameters()) {
          const parameter* pp = any_cast<const parameter*>(x);
          const std::string pn(x->VpiName());
          if (v.count(pn)) continue;
          std::string bits;
          if (pp == nullptr || pp->VpiValue().empty() ||
              pp->VpiValue().find(":-") != std::string::npos ||
              !valueBits(pp->VpiValue(), 62, bits))
            refuse(at, named("interface parameter that is not an integer", pn));
          v[pn] = std::stoll(bits, nullptr, 2);
        }
      if (!have) {
        first = v;
        have = true;
        continue;
      }
      for (const auto& [pn, x] : v)
        if (!first.count(pn) || first.at(pn) != x)
          refuse(at, named("interface parameter of values that differ "
                           "between its instances",
                           pn));
      if (v.size() != first.size())
        refuse(at, std::string("interface parameters that differ between its "
                               "instances: ")
                       .append(n));
    }
    return m_ifcParams[n] = first;
  }

  // A vector type of the interface's parameters: of their values, its
  // bounds constants.
  const typespec* constTs(const typespec* ts, const any* at,
                          const std::string& what) {
    std::vector<const range*> rs;
    if (!packedRanges(ts, rs))
      refuse(at, "interface member that is not a bit or a vector: " + what);
    VectorOfrange* nv = m_ser.MakeRangeVec();
    for (const range* r : rs) {
      int64_t l = 0, h = 0;
      if (!constEval(r->Left_expr(), l) || !constEval(r->Right_expr(), h))
        refuse(at, "interface member of bounds that are not known: " + what);
      auto k = [&](int64_t v) {
        constant* c = m_ser.MakeConstant();
        c->VpiValue("INT:" + std::to_string(v));
        c->VpiConstType(vpiIntConst);
        c->VpiSize(64);
        c->VpiDecompile(std::to_string(v));
        return c;
      };
      range* nr = m_ser.MakeRange();
      nr->Left_expr(k(l));
      nr->Right_expr(k(h));
      nv->push_back(nr);
    }
    if (any_cast<const bit_typespec*>(ts)) {
      bit_typespec* b = m_ser.MakeBit_typespec();
      b->Ranges(nv);
      return b;
    }
    logic_typespec* t = m_ser.MakeLogic_typespec();
    t->Ranges(nv);
    return t;
  }

  const interface_inst* ifcDef(std::string_view defName) const {
    if (m_design->AllInterfaces())
      for (const interface_inst* i : *m_design->AllInterfaces())
        if (i->VpiDefName() == defName) return i;
    return nullptr;
  }

  // The members of an interface the flattening keeps exactly: nets and
  // variables of bits, no logic of the interface (it would run once per
  // instance in each of its users).
  std::vector<std::pair<const any*, const typespec*>> ifcMembers(
      const interface_inst* d, const any* at) {
    const std::string n = plainDef(d->VpiDefName());
    auto no = [&](bool b, const std::string& what) {
      if (b) refuse(at, "interface " + what + ": " + n);
    };
    no(d->Ports() && !d->Ports()->empty(), "with ports");
    no(d->Cont_assigns() && !d->Cont_assigns()->empty(),
       "with a continuous assignment");
    no(d->Process() && !d->Process()->empty(), "with a process");
    no(d->Task_funcs() && !d->Task_funcs()->empty(),
       "with a function or a task");
    no(d->Clocking_blocks() && !d->Clocking_blocks()->empty(),
       "with a clocking block");
    no(d->Assertions() && !d->Assertions()->empty(), "with an assertion");
    no(d->Array_nets() && !d->Array_nets()->empty(), "with an array");
    std::vector<std::pair<const any*, const typespec*>> v;
    if (d->Nets())
      for (const nets* x : *d->Nets()) {
        if (x->UhdmType() != uhdmlogic_net)
          refuse(at, "interface member that is not of bits: " + n + "." +
                         std::string(x->VpiName()));
        if (x->Expr())
          refuse(at, "interface member with an initial value: " + n + "." +
                         std::string(x->VpiName()));
        v.emplace_back(x, actualTs(x->Typespec()));
      }
    if (d->Variables())
      for (const variables* x : *d->Variables()) {
        if (x->Expr())
          refuse(at, "interface member with an initial value: " + n + "." +
                         std::string(x->VpiName()));
        v.emplace_back(x, actualTs(x->Typespec()));
      }
    // The definition leaves out the initial values: its instances in the
    // elaborated design hold them.
    for (const interface_inst* e : elabIfcs(d)) {
      auto init = [&](const any* x, const any* ex) {
        if (ex)
          refuse(at, "interface member with an initial value: " + n + "." +
                         std::string(x->VpiName()));
      };
      if (e->Nets())
        for (const nets* x : *e->Nets()) init(x, x->Expr());
      if (e->Variables())
        for (const variables* x : *e->Variables()) init(x, x->Expr());
    }
    for (const auto& [x, ts] : v) {
      // A packed structure, union or enumeration: a vector of its bits, as
      // in a module.
      const struct_typespec* st = any_cast<const struct_typespec*>(ts);
      const union_typespec* ut = any_cast<const union_typespec*>(ts);
      if ((st && st->VpiPacked()) || (ut && ut->VpiPacked()) ||
          any_cast<const enum_typespec*>(ts)) {
        packedWidth(ts, at);  // refuses what it cannot lay out
        continue;
      }
      if (ts == nullptr || any_cast<const array_typespec*>(ts) ||
          (any_cast<const logic_typespec*>(ts) == nullptr &&
           any_cast<const bit_typespec*>(ts) == nullptr))
        refuse(at, "interface member that is not a bit or a vector: " + n +
                       "." + std::string(x->VpiName()));
      if (tsSigned(ts))
        refuse(at, "signed interface member: " + n + "." +
                       std::string(x->VpiName()));
    }
    std::stable_sort(v.begin(), v.end(), [](const auto& a, const auto& b) {
      return a.first->VpiLineNo() < b.first->VpiLineNo();
    });
    // Of parameters: the types at their values, the same at each instance.
    if (d->Param_assigns() && !d->Param_assigns()->empty()) {
      if (const auto it = m_ifcMembers.find(d); it != m_ifcMembers.end())
        return it->second;
      const std::map<std::string, int64_t>& vals = ifcParams(d, at);
      const std::map<const any*, int64_t> savedV = m_paramValues;
      const std::map<std::string, const parameter*> savedN = m_paramByName;
      for (const param_assign* pa : *d->Param_assigns())
        if (const parameter* pp = any_cast<const parameter*>(pa->Lhs()))
          if (const auto vi = vals.find(std::string(pp->VpiName()));
              vi != vals.end()) {
            m_paramValues[pp] = vi->second;
            m_paramByName[std::string(pp->VpiName())] = pp;
          }
      // The types may name the parameters of the definition or of any
      // instance: all of the same values.
      std::vector<const interface_inst*> scopes{d};
      if (const auto ei = m_elabIfcs.find(std::string(d->VpiDefName()));
          ei != m_elabIfcs.end())
        scopes.insert(scopes.end(), ei->second.begin(), ei->second.end());
      for (const interface_inst* sc : scopes) {
        if (sc->Parameters())
          for (const any* x : *sc->Parameters())
            if (const parameter* pp = any_cast<const parameter*>(x))
              if (const auto vi = vals.find(std::string(pp->VpiName()));
                  vi != vals.end())
                m_paramValues[pp] = vi->second;
        if (sc->Param_assigns())
          for (const param_assign* pa : *sc->Param_assigns())
            if (const parameter* pp = any_cast<const parameter*>(pa->Lhs()))
              if (const auto vi = vals.find(std::string(pp->VpiName()));
                  vi != vals.end())
                m_paramValues[pp] = vi->second;
      }
      try {
        for (auto& [x, ts] : v)
          ts = constTs(ts, at, n + "." + std::string(x->VpiName()));
      } catch (...) {
        m_paramValues = savedV;
        m_paramByName = savedN;
        throw;
      }
      m_paramValues = savedV;
      m_paramByName = savedN;
      m_ifcMembers[d] = v;
    }
    return v;
  }

  // The net standing for `<base>_<member>`, its object declared: refused
  // when its name is another's (VHDL does not tell case).
  const any* ifcFlat(const std::string& base, const any* member,
                     const typespec* ts, const any* at,
                     std::set<std::string>& names) {
    const std::string raw = base + "_" + std::string(member->VpiName());
    if (!names.insert(lower(raw)).second)
      refuse(at,
             "flattened interface member of a name declared elsewhere: " + raw);
    m_ifcFlat.insert(lower(raw));
    logic_net* n = m_ser.MakeLogic_net();
    n->VpiName(raw);
    n->VpiFile(at->VpiFile());
    n->VpiLineNo(at->VpiLineNo());
    n->VpiColumnNo(at->VpiColumnNo());
    ref_typespec* rt = m_ser.MakeRef_typespec();
    rt->Actual_typespec(const_cast<typespec*>(ts));
    n->Typespec(rt);
    Shape sh;
    const std::string vn = vname(raw);
    const std::string t = vhdlType(ts, n, sh, vn);
    addObj(n, vn, sh, t, ts);
    return n;
  }

  // `b.m` of an interface port or instance b: the net of its member.
  const any* ifcRef(const any* e) {
    const hier_path* hp = any_cast<const hier_path*>(e);
    if (hp == nullptr || hp->Path_elems() == nullptr ||
        hp->Path_elems()->empty())
      return nullptr;
    const any* b = hp->Path_elems()->front();
    if (b->UhdmType() != uhdmref_obj) return nullptr;
    const auto it = m_ifcs.find(std::string(b->VpiName()));
    if (it == m_ifcs.end()) return nullptr;
    // `b.m`, `b.m[i]`, `b.m[l:r]`; `b.m.f...` of a member of a packed
    // structure or union type.
    const size_t len = hp->Path_elems()->size();
    const auto t = (*hp->Path_elems())[1]->UhdmType();
    if ((len > 2 && t != uhdmref_obj) ||
        (t != uhdmref_obj && t != uhdmbit_select && t != uhdmpart_select))
      refuse(e, "select or member of an interface member");
    const std::string_view mn = (*hp->Path_elems())[1]->VpiName();
    for (const IfcMember& mm : it->second.ms)
      if (mm.raw == mn) return mm.key;
    refuse(e, "interface member that its modport does not have: " +
                  std::string(hp->VpiName()));
  }

  // The interface and the members of an interface port of a module, with
  // their directions: of its modport, else from their use in the module
  // and in the instances it connects the port to (0: no use).
  struct IfcDirs {
    const interface_inst* def = nullptr;
    std::vector<std::pair<std::string, int>> ms;
  };
  std::map<std::pair<std::string, std::string>, IfcDirs> m_ifcDirs;
  std::set<std::pair<std::string, std::string>> m_ifcDirsOpen;

  // The members `<port>.<member>` that the statements read and write.
  class IfcUse : public UhdmListener {
   public:
    IfcUse(const module_inst* def, std::string_view port)
        : m_def(def), m_port(port) {}
    std::set<std::string> read, written;
    void enterAssignment(const assignment* a) final { lhs.insert(a->Lhs()); }
    void enterCont_assign(const cont_assign* a) final { lhs.insert(a->Lhs()); }
    void enterHier_path(const hier_path* h) final {
      const VectorOfany* el = h->Path_elems();
      if (el == nullptr || el->size() < 2 || el->front()->VpiName() != m_port)
        return;
      // Of the module only: the walk may follow references out of it.
      const any* up = h->VpiParent();
      while (up && up->UhdmType() != uhdmmodule_inst) up = up->VpiParent();
      if (up != m_def) return;
      const std::string m((*el)[1]->VpiName());
      // The target, or a part of a concatenation that is the target.
      bool w = lhs.count(h) != 0;
      if (!w && !callstack.empty())
        if (const operation* op = any_cast<const operation*>(callstack.back()))
          w = op->VpiOpType() == vpiConcatOp && lhs.count(op) != 0;
      (w ? written : read).insert(m);
    }

   private:
    const module_inst* m_def;
    std::string m_port;
    std::set<const any*> lhs;
  };

  // The formal of a connection of an instance: by name, else by position.
  static const port* formalOf(const module_inst* cd, const ref_module* rm,
                              const port* c) {
    if (cd->Ports() == nullptr || rm->Ports() == nullptr) return nullptr;
    if (!c->VpiName().empty()) {
      for (const port* f : *cd->Ports())
        if (lower(f->VpiName()) == lower(c->VpiName())) return f;
      return nullptr;
    }
    const auto& v = *rm->Ports();
    const size_t i = std::find(v.begin(), v.end(), c) - v.begin();
    return i < cd->Ports()->size() ? cd->Ports()->at(i) : nullptr;
  }

  const IfcDirs& ifcDirs(const module_inst* def, const port* f) {
    const std::pair<std::string, std::string> key{
        std::string(def->VpiDefName()), std::string(f->VpiName())};
    if (const auto it = m_ifcDirs.find(key); it != m_ifcDirs.end())
      return it->second;
    if (!m_ifcDirsOpen.insert(key).second)
      refuse(f, "interface port of a module that instantiates itself");
    const ref_obj* lc = any_cast<const ref_obj*>(f->Low_conn());
    const any* act = lc ? lc->Actual_group() : nullptr;
    IfcDirs r;
    // The members the module and the instances it connects the port to
    // read and write.
    IfcUse u(def, f->VpiName());
    if (def->Cont_assigns())
      for (const cont_assign* ca : *def->Cont_assigns()) u.listenAny(ca);
    if (def->Process())
      for (const process_stmt* ps : *def->Process()) u.listenAny(ps);
    if (def->Gen_stmts())
      for (const any* g : *def->Gen_stmts()) u.listenAny(g);
    if (def->Ref_modules())
      for (const ref_module* rm : *def->Ref_modules()) {
        const module_inst* cd = defOf(rm->VpiDefName());
        if (cd == nullptr || rm->Ports() == nullptr) continue;
        for (const port* cp : *rm->Ports()) {
          const any* hc = cp->High_conn();
          if (hc == nullptr || hc->UhdmType() != uhdmref_obj ||
              hc->VpiName() != f->VpiName())
            continue;
          const port* cf = formalOf(cd, rm, cp);
          if (cf == nullptr ||
              !any_cast<const interface_typespec*>(actualTs(cf->Typespec())))
            continue;
          for (const auto& [m, dir] : ifcDirs(cd, cf).ms) {
            if (dir == vpiOutput || dir == vpiInout) u.written.insert(m);
            if (dir == vpiInput || dir == vpiInout) u.read.insert(m);
          }
        }
      }
    if (const modport* mp = any_cast<const modport*>(act)) {
      r.def = mp->Interface_inst();
      if (r.def == nullptr)
        r.def = any_cast<const interface_inst*>(mp->VpiParent());
      if (mp->Io_decls())
        for (const io_decl* io : *mp->Io_decls()) {
          if (io->Expr()) refuse(f, "modport expression");
          int dir = io->VpiDirection();
          if (dir != vpiInput && dir != vpiOutput && dir != vpiInout)
            refuse(f, "modport member of no direction");
          const std::string m(io->VpiName());
          // An output the module leaves alone: another drives it, and a
          // port of it would be a driver of no value.  Read and not
          // written, the port would contradict its use.
          if (dir == vpiOutput && !u.written.count(m)) {
            if (u.read.count(m))
              refuse(f,
                     "interface member that its modport declares an output "
                     "and the module reads and does not write: " +
                         std::string(f->VpiName()) + "." + m);
            dir = 0;
          }
          r.ms.emplace_back(m, dir);
        }
    } else if (const interface_inst* d = any_cast<const interface_inst*>(act)) {
      // No modport: each member by its use.
      r.def = d;
      for (const auto& [x, ts] : ifcMembers(d, f)) {
        const std::string m(x->VpiName());
        r.ms.emplace_back(m, u.written.count(m) ? vpiOutput
                             : u.read.count(m)  ? vpiInput
                                                : 0);
      }
    } else {
      refuse(f, "interface port of no interface");
    }
    if (r.def == nullptr) refuse(f, "interface port of an interface not known");
    m_ifcDirsOpen.erase(key);
    return m_ifcDirs[key] = r;
  }

  // An interface port: a port of each member of its modport, or of each
  // member the module uses.
  std::string ifcPort(const port* p, std::set<std::string>& names) {
    const IfcDirs& dirs = ifcDirs(m_module, p);
    const auto members = ifcMembers(dirs.def, p);
    Ifc ifc;
    ifc.p = p;
    ifc.def = dirs.def;
    std::string out;
    const std::string base(p->VpiName());
    for (const auto& [name, dir] : dirs.ms) {
      if (dir == 0) continue;  // a member it does not use
      const auto mit = std::find_if(
          members.begin(), members.end(),
          [&](const auto& x) { return x.first->VpiName() == name; });
      if (mit == members.end())
        refuse(p, "modport member that is not a net or a variable: " + name);
      IfcMember mm;
      mm.raw = name;
      mm.dir = dir;
      mm.key = ifcFlat(base, mit->first, mit->second, p, names);
      if (mm.dir == vpiInout && !any_cast<const nets*>(mit->first))
        refuse(p, "inout modport member that is not a net");
      const char* mode = mm.dir == vpiInput    ? "in"
                         : mm.dir == vpiOutput ? "out"
                                               : "inout";
      const Obj& o = m_objs.at(mm.key);
      out += std::string(out.empty() ? "" : ";\n") + "    " + o.name + " : " +
             mode + " " + m_types.at(o.name);
      ifc.ms.push_back(mm);
    }
    m_ifcs[base] = ifc;
    return out;
  }

  // An interface instance of the module: a signal of each member.
  std::string ifcInstance(const ref_module* rm, const interface_inst* d,
                          std::set<std::string>& names) {
    if (rm->Ports() && !rm->Ports()->empty())
      refuse(rm, "interface instance with port connections");
    const auto members = ifcMembers(d, rm);
    Ifc ifc;
    ifc.def = d;
    std::string out;
    const std::string base(rm->VpiName());
    for (const auto& [x, ts] : members) {
      IfcMember mm;
      mm.raw = std::string(x->VpiName());
      mm.key = ifcFlat(base, x, ts, rm, names);
      const Obj& o = m_objs.at(mm.key);
      out += "  signal " + o.name + " : " + m_types.at(o.name) +
             (twoState(ts)
                  ? (o.sh.k == Shape::Bit ? " := '0'" : " := (others => '0')")
                  : "") +
             ";\n";
      ifc.ms.push_back(mm);
    }
    m_ifcs[base] = ifc;
    return out;
  }

  // After the statements: each member of an interface port is written as
  // its modport says, and no member has two writers (the module's
  // processes and assignments, and its instances' output members).
  void ifcCheckWrites(const std::map<const any*, int>& drivers) {
    for (const auto& [n, ifc] : m_ifcs)
      for (const IfcMember& mm : ifc.ms) {
        const auto d = drivers.find(mm.key);
        const int own = d == drivers.end() ? 0 : d->second;
        const auto c = m_ifcChildWrites.find(mm.key);
        const int kids = c == m_ifcChildWrites.end() ? 0 : c->second;
        const std::string what = n + "." + mm.raw;
        const any* at = ifc.p ? static_cast<const any*>(ifc.p) : mm.key;
        // The module's writers of disjoint static bits are one; an
        // instance's output member drives all of it.
        if (kids > 1 || (kids && own) || (own > 1 && !m_shared.count(mm.key)))
          refuse(at, "interface member of two writers: " + what);
        if (ifc.p && mm.dir == vpiInput && own + kids > 0)
          refuse(at,
                 "interface member that its modport declares an input and "
                 "the module writes: " +
                     what);
        if (ifc.p && mm.dir == vpiOutput && own + kids == 0)
          refuse(at,
                 "interface member that its modport declares an output and "
                 "the module does not write: " +
                     what);
      }
  }

  // The port map of an instance's interface port `.b(x)`: each member of
  // the formal's port to the member of x, an interface instance or port
  // of the parent.
  std::string ifcConnect(const module_inst* cd, const port* p, const port* f) {
    const IfcDirs& dirs = ifcDirs(cd, f);
    const any* hc = p->High_conn();
    if (hc == nullptr || hc->UhdmType() != uhdmref_obj)
      refuse(p, "interface port connected to an expression or left open");
    const auto it = m_ifcs.find(std::string(hc->VpiName()));
    if (it == m_ifcs.end())
      refuse(p, "interface port connected to what is not an interface");
    if (it->second.def == nullptr ||
        it->second.def->VpiDefName() != dirs.def->VpiDefName())
      refuse(p, "interface port connected to another interface");
    std::string pm;
    for (const auto& [name, dir] : dirs.ms) {
      if (dir == 0) continue;
      const IfcMember* pmm = nullptr;
      for (const IfcMember& x : it->second.ms)
        if (x.raw == name) pmm = &x;
      if (pmm == nullptr)
        refuse(p, "interface member that the parent's port does not have: " +
                      std::string(hc->VpiName()) + "." + name);
      if (dir == vpiOutput || dir == vpiInout) m_ifcChildWrites[pmm->key]++;
      pm += std::string(pm.empty() ? "" : ",\n") + "      " +
            vname(std::string(f->VpiName()) + "_" + name) + " => " +
            m_objs.at(pmm->key).name;
    }
    return pm;
  }

  // A concurrent assertion (`assert property`, `assume property`, `cover
  // property`, `restrict property`, a checker instance): no logic of the
  // design, left out with a note and a comment in its place.
  static const char* assertionKind(const any* a) {
    switch (a->UhdmType()) {
      case uhdmassert_stmt:
        return "assert property";
      case uhdmassume:
        return "assume property";
      case uhdmcover:
        return "cover property";
      case uhdmrestrict:
        return "restrict property";
      case uhdmchecker_inst:
        return "checker instance";
      default:
        return nullptr;
    }
  }

  std::string dropAssertion(const any* a, int d) {
    const char* k = assertionKind(a);
    if (k == nullptr)
      refuse(a, "assertion " + std::string(UhdmName(a->UhdmType())));
    m_notes.push_back(
        {a, std::string("concurrent assertion dropped (") + k + ")"});
    const std::string f =
        std::filesystem::path(std::string(a->VpiFile())).filename().string();
    return std::string(2 * d, ' ') +
           "-- sv2vhd: dropped concurrent assertion (" + k + ") at " + f + ":" +
           std::to_string(a->VpiLineNo()) + "\n";
  }

  // ---------------------------------------------------------------- types

  // A value's shape: a scalar bit, a vector, or a 32-bit integer
  // (a parameter, an unsized literal).
  struct Shape {
    enum Kind { Bit, Vec, Int } k = Bit;
    std::string width;  // VHDL integer expression
  };

  static const typespec* actualTs(const ref_typespec* r) {
    return r ? r->Actual_typespec() : nullptr;
  }

  // `parameter [3:0] M`, a packed range and no type: an int_typespec of
  // that range, a vector of it (IEEE 1800-2017 6.20.2), signed if declared
  // so.
  static bool rangedInt(const typespec* ts) {
    const int_typespec* t = any_cast<const int_typespec*>(ts);
    return t && t->Ranges() && !t->Ranges()->empty();
  }

  // The width of an integer type (int, integer, byte, shortint, longint),
  // or 0 for another type (a ranged int_typespec is a vector).
  static int64_t intTypeWidth(const typespec* ts) {
    if (ts == nullptr || rangedInt(ts)) return 0;
    switch (ts->UhdmType()) {
      case uhdmint_typespec:
      case uhdminteger_typespec:
        return 32;
      case uhdmbyte_typespec:
        return 8;
      case uhdmshort_int_typespec:
        return 16;
      case uhdmlong_int_typespec:
        return 64;
      default:
        return 0;
    }
  }

  // Whether a type is of 2-state bits (bit, int, byte, shortint, longint):
  // its objects start at 0 (IEEE 1800-2017 6.8), where a std_logic starts
  // at 'U'.
  static bool twoState(const typespec* ts) {
    if (ts == nullptr || rangedInt(ts)) return false;
    switch (ts->UhdmType()) {
      case uhdmbit_typespec:
      case uhdmint_typespec:
      case uhdmbyte_typespec:
      case uhdmshort_int_typespec:
      case uhdmlong_int_typespec:
        return true;
      default:
        return false;
    }
  }

  // Whether a type is signed: an integer type not declared unsigned, a
  // vector declared signed.
  static bool tsSigned(const typespec* ts) {
    if (ts == nullptr) return false;
    if (const auto* t = any_cast<const logic_typespec*>(ts))
      return t->VpiSigned();
    if (const auto* t = any_cast<const bit_typespec*>(ts))
      return t->VpiSigned();
    if (const auto* t = any_cast<const int_typespec*>(ts))
      return t->VpiSigned();
    if (const auto* t = any_cast<const integer_typespec*>(ts))
      return t->VpiSigned();
    if (const auto* t = any_cast<const byte_typespec*>(ts))
      return t->VpiSigned();
    if (const auto* t = any_cast<const short_int_typespec*>(ts))
      return t->VpiSigned();
    if (const auto* t = any_cast<const long_int_typespec*>(ts))
      return t->VpiSigned();
    return false;
  }

  // A packed dimension of a vector of bits of more than one: its bounds,
  // VHDL integer expressions (literals when no parameter of the module
  // sets them), and their values at the parameters' defaults.
  struct PDim {
    std::string l, r;
    int64_t lv = 0, rv = 0;
    bool fixed = true;
    bool down() const { return lv >= rv; }
    // The number of its indices.
    std::string width() const {
      if (fixed) return std::to_string((lv > rv ? lv - rv : rv - lv) + 1);
      const std::string& hi = down() ? l : r;
      const std::string& lo = down() ? r : l;
      return lo == "0" ? "(" + hi + " + 1)" : "(" + hi + " - " + lo + " + 1)";
    }
  };

  // Whether two objects are at the same place of the same file.
  static bool samePlace(const any* a, const any* b) {
    return a->VpiFile() == b->VpiFile() && a->VpiLineNo() == b->VpiLineNo() &&
           a->VpiColumnNo() == b->VpiColumnNo() &&
           a->VpiEndLineNo() == b->VpiEndLineNo() &&
           a->VpiEndColumnNo() == b->VpiEndColumnNo();
  }

  // The ranges of a vector of bits, outermost first: a logic type's own,
  // then those of its element type (`byte_t [1:0]`).  False for an element
  // that is not of bits.
  static bool packedRanges(const typespec* ts, std::vector<const range*>& rs) {
    if (const logic_typespec* lt = any_cast<const logic_typespec*>(ts)) {
      const typespec* el = actualTs(lt->Elem_typespec());
      // A typedef of a packed array (`typedef ele_t [1:0] sh_t`) repeats
      // the ranges of the type it names, its element: counted once.
      const logic_typespec* elt = any_cast<const logic_typespec*>(el);
      const bool copy =
          lt->Ranges() && !lt->Ranges()->empty() && elt && elt->Ranges() &&
          !elt->Ranges()->empty() &&
          samePlace(lt->Ranges()->front(), elt->Ranges()->front());
      if (lt->Ranges() && !copy)
        for (const range* r : *lt->Ranges()) rs.push_back(r);
      return el == nullptr || packedRanges(el, rs);
    }
    if (rangedInt(ts)) {
      for (const range* r : *any_cast<const int_typespec*>(ts)->Ranges())
        rs.push_back(r);
      return true;
    }
    if (const bit_typespec* bt = any_cast<const bit_typespec*>(ts)) {
      if (bt->Ranges())
        for (const range* r : *bt->Ranges()) rs.push_back(r);
      return true;
    }
    return false;
  }

  // The dimensions of a packed vector of bits of more than one, outermost
  // first: one VHDL vector of all its bits, the first dimension's highest
  // element in its highest bits.  Empty for another type.
  std::vector<PDim> pdims(const typespec* ts, const any* at) {
    std::vector<PDim> ds;
    std::vector<const range*> rs;
    if (any_cast<const logic_typespec*>(ts) == nullptr &&
        any_cast<const bit_typespec*>(ts) == nullptr && !rangedInt(ts))
      return ds;
    if (!packedRanges(ts, rs))
      refuse(at, "packed array of an element that is not of bits");
    if (rs.size() < 2) return ds;
    for (const range* rg : rs) {
      PDim d;
      if (!constEval(rg->Left_expr(), d.lv) ||
          !constEval(rg->Right_expr(), d.rv))
        refuse(at, "vector range whose direction is not known");
      if (d.lv < 0 || d.rv < 0)
        refuse(at, "vector range with a negative bound");
      d.fixed = !readsModuleParam(rg->Left_expr()) &&
                !readsModuleParam(rg->Right_expr());
      d.l = d.fixed ? std::to_string(d.lv) : intex(rg->Left_expr());
      d.r = d.fixed ? std::to_string(d.rv) : intex(rg->Right_expr());
      ds.push_back(d);
    }
    return ds;
  }

  // The number of bits of an element of the dimension `k` of `ds` (of all
  // the bits at k = -1): a literal when the dimensions are fixed.
  static std::string elemBits(const std::vector<PDim>& ds, int k) {
    int64_t n = 1;
    std::string t;
    int terms = 0;
    for (size_t j = k + 1; j < ds.size(); j++) {
      if (ds[j].fixed) {
        n *= (ds[j].lv > ds[j].rv ? ds[j].lv - ds[j].rv : ds[j].rv - ds[j].lv) +
             1;
      } else {
        t += (t.empty() ? "" : " * ") + ds[j].width();
        terms++;
      }
    }
    if (t.empty()) return std::to_string(n);
    if (n == 1 && terms == 1) return t;
    return "(" + (n == 1 ? t : std::to_string(n) + " * " + t) + ")";
  }

  // The vector range of a typespec: "" for a scalar.  Refuses what is not
  // a bit or a packed vector of bits; one of more than one dimension is
  // one vector of all its bits (pdims).
  std::string rangeOf(const typespec* ts, const any* at, bool* scalar) {
    *scalar = true;
    if (ts == nullptr) return "";
    if (const int64_t w = intTypeWidth(ts)) {
      *scalar = false;
      return std::to_string(w - 1) + " downto 0";
    }
    if (const std::vector<PDim> ds = pdims(ts, at); !ds.empty()) {
      *scalar = false;
      const std::string w = elemBits(ds, -1);
      bool lit = true;
      for (const PDim& d : ds) lit = lit && d.fixed;
      return (lit ? std::to_string(std::stoll(w) - 1) : w + " - 1") +
             " downto 0";
    }
    if (const logic_typespec* lt = any_cast<const logic_typespec*>(ts)) {
      if (const logic_typespec* el =
              any_cast<const logic_typespec*>(actualTs(lt->Elem_typespec())))
        if (lt->Ranges() == nullptr || lt->Ranges()->empty())
          return rangeOf(el, at, scalar);
      if (lt->Ranges() == nullptr || lt->Ranges()->empty()) return "";
      *scalar = false;
      return rangeText(lt->Ranges()->front(), at);
    }
    if (const bit_typespec* bt = any_cast<const bit_typespec*>(ts)) {
      if (bt->Ranges() == nullptr || bt->Ranges()->empty()) return "";
      *scalar = false;
      return rangeText(bt->Ranges()->front(), at);
    }
    if (rangedInt(ts)) {
      *scalar = false;
      return rangeText(any_cast<const int_typespec*>(ts)->Ranges()->front(),
                       at);
    }
    if (const enum_typespec* et = any_cast<const enum_typespec*>(ts)) {
      const typespec* b = actualTs(et->Base_typespec());
      if (b == nullptr) refuse(at, "enumeration of base type int (signed)");
      return rangeOf(b, at, scalar);
    }
    if (any_cast<const struct_typespec*>(ts) ||
        any_cast<const union_typespec*>(ts)) {
      *scalar = false;
      return std::to_string(packedWidth(ts, at) - 1) + " downto 0";
    }
    refuse(at, "type that is not a bit or a vector of bits (" +
                   UhdmName(ts->UhdmType()) + ")");
  }

  // Whether an expression reads a parameter of the module, whose value an
  // instance may override.
  // Whether an expression reads a local parameter of the module (a
  // constant of the architecture, which its entity does not see).
  bool readsLocalParam(const any* e) const {
    if (e == nullptr) return false;
    if (const parameter* p = paramOf(e))
      return m_paramValues.count(p) != 0 && p->VpiLocalParam();
    if (const operation* o = any_cast<const operation*>(e))
      if (o->Operands())
        for (const any* a : *o->Operands())
          if (readsLocalParam(unTag(a))) return true;
    return false;
  }

  bool readsModuleParam(const any* e) const {
    if (e == nullptr) return false;
    if (const parameter* p = paramOf(e)) return m_paramValues.count(p) != 0;
    if (const operation* o = any_cast<const operation*>(e))
      if (o->Operands())
        for (const any* a : *o->Operands())
          if (readsModuleParam(unTag(a))) return true;
    // $clog2(P) and the like.
    if (const tf_call* f = any_cast<const tf_call*>(e))
      if (f->Tf_call_args())
        for (const any* a : *f->Tf_call_args())
          if (readsModuleParam(a)) return true;
    return false;
  }

  // The width of a packed type of bits: a bit, a vector of one dimension,
  // a packed structure or union of them, an enumeration of such a base.
  // Its bounds are constants, not of a parameter of the module: the
  // translation lays out its members at fixed offsets.  Refuses the other
  // types, and a signed one.
  int64_t packedWidth(const typespec* ts, const any* at) {
    if (ts == nullptr) return 1;
    if (tsSigned(ts)) refuse(at, "signed type in a packed type");
    if (const enum_typespec* et = any_cast<const enum_typespec*>(ts)) {
      const typespec* b = actualTs(et->Base_typespec());
      if (b == nullptr) refuse(at, "enumeration of base type int (signed)");
      return packedWidth(b, at);
    }
    if (const struct_typespec* st = any_cast<const struct_typespec*>(ts)) {
      if (!st->VpiPacked()) refuse(at, "unpacked structure");
      if (st->VpiSigned()) refuse(at, "signed type");
      int64_t w = 0;
      if (st->Members())
        for (const typespec_member* mb : *st->Members())
          w += packedWidth(actualTs(mb->Typespec()), at);
      if (w < 1) refuse(at, "structure of no bits");
      return w;
    }
    if (const union_typespec* ut = any_cast<const union_typespec*>(ts)) {
      if (!ut->VpiPacked()) refuse(at, "unpacked union");
      if (ut->VpiTagged()) refuse(at, "tagged union");
      int64_t w = -1;
      if (ut->Members())
        for (const typespec_member* mb : *ut->Members()) {
          const int64_t m = packedWidth(actualTs(mb->Typespec()), at);
          if (w >= 0 && m != w) refuse(at, "union of members of two widths");
          w = m;
        }
      if (w < 1) refuse(at, "union of no bits");
      return w;
    }
    bool scalar = true;
    rangeOf(ts, at, &scalar);
    if (scalar) return 1;
    if (const std::vector<PDim> ds = pdims(ts, at); !ds.empty()) {
      for (const PDim& d : ds)
        if (!d.fixed) refuse(at, "packed type of a width that is not constant");
      return std::stoll(elemBits(ds, -1));
    }
    std::vector<const range*> rs;
    packedRanges(ts, rs);
    const range* rg = rs.empty() ? nullptr : rs.front();
    int64_t l = 0, r = 0;
    if (rg == nullptr || !constEval(rg->Left_expr(), l) ||
        !constEval(rg->Right_expr(), r) || readsModuleParam(rg->Left_expr()) ||
        readsModuleParam(rg->Right_expr()))
      refuse(at, "packed type of a width that is not constant");
    return (l > r ? l - r : r - l) + 1;
  }

  // The bounds of a vector type of constant bounds: [l:r].  A packed
  // structure or union is [w-1:0].
  bool vecBounds(const typespec* ts, int64_t& l, int64_t& r) {
    if (const int64_t w = intTypeWidth(ts)) {
      l = w - 1;
      r = 0;
      return true;
    }
    if (const enum_typespec* et = any_cast<const enum_typespec*>(ts))
      return vecBounds(actualTs(et->Base_typespec()), l, r);
    if (any_cast<const struct_typespec*>(ts) ||
        any_cast<const union_typespec*>(ts)) {
      l = packedWidth(ts, ts) - 1;
      r = 0;
      return true;
    }
    std::vector<const range*> rs;
    packedRanges(ts, rs);
    if (rs.empty()) return false;
    // Of more than one dimension: the one vector of all its bits.
    int64_t n = 1;
    for (const range* rg : rs) {
      if (!constEval(rg->Left_expr(), l) || !constEval(rg->Right_expr(), r))
        return false;
      n *= (l > r ? l - r : r - l) + 1;
    }
    if (rs.size() > 1) {
      l = n - 1;
      r = 0;
    }
    return true;
  }

  // The enumeration constant a reference names, or null.
  static const enum_const* enumOf(const any* e) {
    if (const ref_obj* r = any_cast<const ref_obj*>(e))
      if (e->UhdmType() == uhdmref_obj)
        return any_cast<const enum_const*>(r->Actual_group());
    return nullptr;
  }

  int64_t enumWidth(const enum_const* c) {
    if (const enum_typespec* et =
            any_cast<const enum_typespec*>(c->VpiParent()))
      return packedWidth(et, c);
    refuse(c, "enumeration constant of no type");
  }

  // An enumeration constant as an `unsigned` of `w` bits.
  std::string enumEx(const enum_const* c, const any* at, const std::string& w) {
    const int64_t n = enumWidth(c);
    std::string bits;
    if (!valueBits(c->VpiValue(), n, bits))
      refuse(at, "enumeration constant of X or Z bits");
    return resized("unsigned'(\"" + bits + "\")", std::to_string(n), w);
  }

  // Whether an expression calls a function.
  // Of a tagged pattern (`b: x` of `'{b: x}`), its value, which a walk
  // of an expression reads.
  static const any* unTag(const any* a) {
    if (const tagged_pattern* t = any_cast<const tagged_pattern*>(a))
      return t->Pattern();
    return a;
  }

  static bool hasCall(const any* e) {
    if (e == nullptr) return false;
    if (any_cast<const func_call*>(e)) return true;
    if (const operation* o = any_cast<const operation*>(e))
      if (o->Operands())
        for (const any* a : *o->Operands())
          if (hasCall(unTag(a))) return true;
    return false;
  }

  // The ranges of an object's type.
  static const VectorOfrange* rangesOf(const any* o) {
    const ref_typespec* rt = nullptr;
    if (const port* p = any_cast<const port*>(o))
      rt = p->Typespec();
    else if (const nets* n = any_cast<const nets*>(o))
      rt = n->Typespec();
    else if (const variables* v = any_cast<const variables*>(o))
      rt = v->Typespec();
    const typespec* ts = rt ? rt->Actual_typespec() : nullptr;
    if (const logic_typespec* lt = any_cast<const logic_typespec*>(ts))
      return lt->Ranges();
    if (const bit_typespec* bt = any_cast<const bit_typespec*>(ts))
      return bt->Ranges();
    if (rangedInt(ts)) return any_cast<const int_typespec*>(ts)->Ranges();
    return nullptr;
  }

  // A range of an object of the module that calls a function (`wire
  // [f(0)-1:0] x`): its bounds in the elaborated instances, which evaluate
  // the call, when every instance has the same and neither the call nor a
  // function of the module names a parameter an instance may set.
  std::string calledRange(const range* r, const any* at) {
    if (m_module == nullptr) refuse(at, "range that calls a function");
    const VectorOfrange* own = rangesOf(at);
    size_t idx = 0;
    if (own == nullptr) refuse(at, "range that calls a function");
    while (idx < own->size() && (*own)[idx] != r) idx++;
    if (idx == own->size()) refuse(at, "range that calls a function");
    if (readsModuleParam(r->Left_expr()) || readsModuleParam(r->Right_expr()))
      refuse(at, "range that calls a function and reads a parameter");
    if (m_module->Task_funcs())
      for (const task_func* f : *m_module->Task_funcs())
        if (const std::string pn = namedParam(f); !pn.empty())
          refuse(at,
                 "range that calls a function of a module whose "
                 "functions read a parameter: " +
                     pn);
    const auto it = m_elabByDef.find(std::string(m_module->VpiDefName()));
    if (it == m_elabByDef.end()) refuse(at, "range that calls a function");
    std::optional<std::pair<int64_t, int64_t>> lr;
    const std::string n(at->VpiName());
    for (const module_inst* m : it->second) {
      const any* e = nullptr;
      if (m->Ports())
        for (const port* p : *m->Ports())
          if (p->VpiName() == n) e = p;
      if (e == nullptr && m->Nets())
        for (const nets* x : *m->Nets())
          if (x->VpiName() == n) e = x;
      if (e == nullptr && m->Variables())
        for (const variables* x : *m->Variables())
          if (x->VpiName() == n) e = x;
      const VectorOfrange* rs = e ? rangesOf(e) : nullptr;
      int64_t l = 0, rv = 0;
      if (rs == nullptr || rs->size() <= idx ||
          !constEval((*rs)[idx]->Left_expr(), l) ||
          !constEval((*rs)[idx]->Right_expr(), rv))
        refuse(at,
               "range that calls a function the elaboration does not "
               "evaluate");
      if (lr && *lr != std::make_pair(l, rv))
        refuse(at,
               "range that calls a function of values that differ "
               "between instances");
      lr = std::make_pair(l, rv);
    }
    if (!lr) refuse(at, "range that calls a function");
    if (lr->first < 0 || lr->second < 0)
      refuse(at, "vector range with a negative bound");
    return std::to_string(lr->first) +
           (lr->first >= lr->second ? " downto " : " to ") +
           std::to_string(lr->second);
  }

  std::string rangeText(const range* r, const any* at) {
    if (hasCall(r->Left_expr()) || hasCall(r->Right_expr()))
      return calledRange(r, at);
    const std::string l = intex(r->Left_expr()), rr = intex(r->Right_expr());
    int64_t lv = 0, rv = 0;
    const bool lk = constEval(r->Left_expr(), lv),
               rk = constEval(r->Right_expr(), rv);
    if (!lk || !rk) refuse(at, "vector range whose direction is not known");
    if (lv < 0 || rv < 0) refuse(at, "vector range with a negative bound");
    return l + (lv >= rv ? " downto " : " to ") + rr;
  }

  // The declared VHDL type of a SystemVerilog object, and its shape.
  std::string vhdlType(const typespec* ts, const any* at, Shape& sh,
                       const std::string& name) {
    bool scalar = true;
    const std::string r = rangeOf(ts, at, &scalar);
    if (scalar) {
      sh.k = Shape::Bit;
      sh.width = "1";
      return "std_logic";
    }
    sh.k = Shape::Vec;
    sh.width = name + "'length";
    return "std_logic_vector(" + r + ")";
  }

  // --------------------------------------------------------------- values

  // A constant's bits, MSB first, `n` of them; false when it has X / Z
  // digits.
  static bool constBits(const constant* k, int64_t n, std::string& bits) {
    return valueBits(k->VpiValue(), n, bits);
  }

  // A UHDM value's bits ("UINT:5", "BIN:0101", ...), as constBits.
  static bool valueBits(std::string_view v, int64_t n, std::string& bits) {
    std::string b;
    auto colon = v.find(':');
    if (colon == std::string_view::npos) return false;
    std::string_view kind = v.substr(0, colon), digits = v.substr(colon + 1);
    if (kind == "BIN") {
      b = std::string(digits);
    } else if (kind == "HEX" || kind == "OCT") {
      const int per = kind == "HEX" ? 4 : 3;
      for (char c : digits) {
        int d;
        if (c >= '0' && c <= '9')
          d = c - '0';
        else if (c >= 'a' && c <= 'f')
          d = c - 'a' + 10;
        else if (c >= 'A' && c <= 'F')
          d = c - 'A' + 10;
        else
          return false;
        for (int i = per - 1; i >= 0; i--) b += ((d >> i) & 1) ? '1' : '0';
      }
    } else if (kind == "UINT" || kind == "INT" || kind == "DEC") {
      int64_t x = 0;
      try {
        x = std::stoll(std::string(digits));
      } catch (...) {
        return false;
      }
      for (int64_t i = std::min<int64_t>(n, 64) - 1; i >= 0; i--)
        b += ((static_cast<uint64_t>(x) >> i) & 1) ? '1' : '0';
      if (n > 64) b = std::string(n - 64, x < 0 ? '1' : '0') + b;
    } else {
      return false;
    }
    if (b.find_first_not_of("01") != std::string::npos) return false;
    if (static_cast<int64_t>(b.size()) > n)
      b = b.substr(b.size() - n);
    else
      b = std::string(n - b.size(), '0') + b;
    bits = b;
    return true;
  }

  // A literal as a 32-bit two-state integer holds it, `int` (signed) or
  // `int unsigned` (IEEE 1800-2023 6.11, 6.24.1): an X or Z bit is 0, the
  // bits beyond 32 are dropped, and a signed literal of fewer bits extends
  // its sign.
  static bool twoStateInt(const constant* k, bool sgn, int64_t& v) {
    // '0, '1, 'x, 'z fill the 32 bits (IEEE 1800-2023 5.7.1).
    if (const std::string_view f = k->VpiDecompile();
        f.size() == 2 && f[0] == '\'') {
      if (f[1] == '1') {
        v = sgn ? -1 : int64_t{0xFFFFFFFF};
        return true;
      }
      if (f[1] == '0' || f[1] == 'x' || f[1] == 'X' || f[1] == 'z' ||
          f[1] == 'Z') {
        v = 0;
        return true;
      }
    }
    const std::string_view s = k->VpiValue();
    const size_t colon = s.find(':');
    if (colon == std::string_view::npos) return false;
    const std::string_view kind = s.substr(0, colon), d = s.substr(colon + 1);
    const bool xz = d.find_first_of("xXzZ?") != std::string_view::npos;
    std::string bits;
    if (kind == "BIN" || kind == "OCT" || kind == "HEX") {
      int per = 4;
      if (kind == "BIN")
        per = 1;
      else if (kind == "OCT")
        per = 3;
      for (const char c : d) {
        int x = 0;
        if (c == 'x' || c == 'X' || c == 'z' || c == 'Z' || c == '?')
          x = 0;
        else if (c >= '0' && c <= '9')
          x = c - '0';
        else if (c >= 'a' && c <= 'f')
          x = c - 'a' + 10;
        else if (c >= 'A' && c <= 'F')
          x = c - 'A' + 10;
        else
          return false;
        if (x >= (1 << per)) return false;
        for (int i = per - 1; i >= 0; i--) bits += ((x >> i) & 1) ? '1' : '0';
      }
    } else if (kind == "DEC" || kind == "INT" || kind == "UINT") {
      uint64_t u = 0;
      if (!(kind == "DEC" && xz)) {
        try {
          u = kind == "UINT"
                  ? std::stoull(std::string(d))
                  : static_cast<uint64_t>(std::stoll(std::string(d)));
        } catch (...) {
          return false;
        }
      }
      for (int i = 63; i >= 0; i--) bits += ((u >> i) & 1) ? '1' : '0';
    } else {
      return false;
    }
    if (bits.empty()) return false;
    // The digits fill the literal's size with 0 (or are cut to it); only
    // then does a signed one extend from its size: 32'so7 is 7, 4'sb1111
    // is -1 (IEEE 1800-2023 5.7.1).
    if (const int w = k->VpiSize(); w > 0 && w <= 64) {
      const size_t n = static_cast<size_t>(w);
      if (bits.size() > n)
        bits = bits.substr(bits.size() - n);
      else if (bits.size() < n)
        bits = std::string(n - bits.size(), '0') + bits;
    }
    if (bits.size() < 32) {
      const char fill =
          constSigned(k) && !xz && bits.front() == '1' ? '1' : '0';
      bits = std::string(32 - bits.size(), fill) + bits;
    }
    const uint32_t u = static_cast<uint32_t>(
        std::stoull(bits.substr(bits.size() - 32), nullptr, 2));
    v = sgn ? static_cast<int64_t>(static_cast<int32_t>(u))
            : static_cast<int64_t>(u);
    return true;
  }

  // The bits of a based literal of X or Z digits, MSB first ('X', 'Z'):
  // a leftmost X or Z extends it to its width (IEEE 1800-2017 5.7.1).
  static bool xzBits(const constant* k, int64_t n, std::string& bits) {
    std::string_view v = k->VpiValue();
    const size_t colon = v.find(':');
    if (colon == std::string_view::npos) return false;
    const std::string_view kind = v.substr(0, colon);
    const int per = kind == "BIN"   ? 1
                    : kind == "OCT" ? 3
                    : kind == "HEX" ? 4
                                    : 0;
    if (per == 0) return false;
    std::string b;
    for (char c : v.substr(colon + 1)) {
      const char l = static_cast<char>(std::tolower((unsigned char)c));
      if (l == 'x' || l == 'z' || l == '?') {
        b += std::string(per, l == 'x' ? 'X' : 'Z');
        continue;
      }
      int d = 0;
      if (l >= '0' && l <= '9')
        d = l - '0';
      else if (l >= 'a' && l <= 'f')
        d = l - 'a' + 10;
      else
        return false;
      if (d >= (1 << per)) return false;
      for (int i = per - 1; i >= 0; i--) b += ((d >> i) & 1) ? '1' : '0';
    }
    if (b.empty() || b.find_first_of("XZ") == std::string::npos) return false;
    if (static_cast<int64_t>(b.size()) > n)
      b = b.substr(b.size() - n);
    else
      b = std::string(n - b.size(), b[0] == 'X' || b[0] == 'Z' ? b[0] : '0') +
          b;
    bits = b;
    return true;
  }

  // The width of a sized constant; an unsized based literal ('h1) has 32.
  static int64_t constSize(const constant* k) {
    std::string_view d = k->VpiDecompile();
    if (d.empty() || d[0] != '\'') return k->VpiSize() > 0 ? k->VpiSize() : 32;
    // At least 32 bits, more when the value needs them (as Verilator and
    // yosys read it).
    size_t i = 1;
    if (i < d.size() && (d[i] == 's' || d[i] == 'S')) i++;
    if (i >= d.size()) return 32;
    const char b = static_cast<char>(std::tolower((unsigned char)d[i++]));
    const int per = b == 'h' ? 4 : b == 'o' ? 3 : b == 'b' ? 1 : 0;
    int64_t bits = 0;
    if (per == 0) {
      uint64_t v = 0;
      for (; i < d.size(); i++)
        if (std::isdigit((unsigned char)d[i])) {
          if (v > (UINT64_MAX - 9) / 10) return 64;
          v = v * 10 + (d[i] - '0');
        }
      while (v) {
        bits++;
        v >>= 1;
      }
    } else {
      bool lead = true;
      for (; i < d.size(); i++) {
        const char c = static_cast<char>(std::tolower((unsigned char)d[i]));
        if (c == '_' || c == ' ') continue;
        const int v = std::isdigit((unsigned char)c) ? c - '0'
                      : (c >= 'a' && c <= 'f')       ? c - 'a' + 10
                                                     : 0;
        if (lead && v == 0) continue;
        if (lead) {
          int nb = 0;
          for (int t = v; t; t >>= 1) nb++;
          bits = nb;
          lead = false;
        } else {
          bits += per;
        }
      }
    }
    return std::max<int64_t>(32, bits);
  }

  // Whether a constant is written without a size (an integer).
  static bool unsized(const constant* k) {
    std::string_view d = k->VpiDecompile();
    return d.find('\'') == std::string_view::npos;
  }

  // `parameter P = 1'b0`, with no type: Surelog gives it an int_typespec
  // over the whole declaration, the value included, where a declared
  // type ends before the name.
  static bool untypedParam(const parameter* p) {
    const typespec* ts = actualTs(p->Typespec());
    if (ts == nullptr) return true;
    return ts->VpiEndLineNo() > p->VpiLineNo() ||
           (ts->VpiEndLineNo() == p->VpiLineNo() &&
            ts->VpiEndColumnNo() > p->VpiColumnNo());
  }

  // '0 '1 'x 'z: a fill literal.
  static bool fill(const constant* k, char& c) {
    std::string_view d = k->VpiDecompile();
    if (d.size() == 2 && d[0] == '\'') {
      c = static_cast<char>(std::tolower((unsigned char)d[1]));
      return true;
    }
    return false;
  }

  // A parameter of a declared bit or logic type (`parameter logic [7:0]
  // P`), or of a packed structure or union, not an integer.
  static bool vecParamType(const parameter* p, const typespec* ts) {
    return ts != nullptr && !untypedParam(p) &&
           (any_cast<const logic_typespec*>(ts) ||
            any_cast<const bit_typespec*>(ts) || rangedInt(ts) ||
            packedAggregate(ts) || vecEnum(ts));
  }

  // An enumeration of a base vector type (`enum logic [1:0]`).
  static bool vecEnum(const typespec* ts) {
    const enum_typespec* et = any_cast<const enum_typespec*>(ts);
    if (et == nullptr) return false;
    const typespec* b = actualTs(et->Base_typespec());
    return any_cast<const logic_typespec*>(b) ||
           any_cast<const bit_typespec*>(b);
  }

  static bool packedAggregate(const typespec* ts) {
    if (const struct_typespec* st = any_cast<const struct_typespec*>(ts))
      return st->VpiPacked();
    if (const union_typespec* ut = any_cast<const union_typespec*>(ts))
      return ut->VpiPacked();
    return false;
  }

  // The name a tagged pattern gives its member (`b` of `'{b: 1}`), or
  // `default`; empty of one keyed by a type.
  static std::string_view patternKey(const tagged_pattern* t) {
    const ref_typespec* r = t->Typespec();
    const typespec* k = r ? r->Actual_typespec() : nullptr;
    if (any_cast<const string_typespec*>(k) == nullptr) return {};
    return k->VpiName();
  }

  // The bits of an ordered pattern of a packed array of dimensions of
  // `sizes` from `k` (`'{4'h1, 4'h2}` of `bit [1:0][3:0]`), n bits, its
  // first element in the highest; an element of more dimensions is a
  // pattern of them or a value of its bits.
  bool patternBits(const any* v, const std::vector<int64_t>& sizes, size_t k,
                   int64_t n, std::string& bits) {
    const operation* o = any_cast<const operation*>(v);
    if (k >= sizes.size() || o == nullptr ||
        o->VpiOpType() != vpiAssignmentPatternOp || o->Operands() == nullptr)
      return paramBits(v, n, bits);
    const VectorOfany& ops = *o->Operands();
    if (static_cast<int64_t>(ops.size()) != sizes[k]) return false;
    const int64_t w = n / sizes[k];
    bits.clear();
    for (const any* x : ops) {
      if (any_cast<const tagged_pattern*>(x)) return false;
      std::string b;
      if (!patternBits(x, sizes, k + 1, w, b)) return false;
      bits += b;
    }
    return true;
  }

  // The bits of a value of the packed type `ts`, `n` of them, MSB first:
  // a value paramBits takes, a cast to the type, or an assignment pattern
  // of a packed structure, its members in order or by name and a
  // default.  False of another value.
  bool typedBits(const any* v, const typespec* ts, int64_t n,
                 std::string& bits) {
    if (const ref_obj* r = any_cast<const ref_obj*>(v))
      if (const enum_const* ec = any_cast<const enum_const*>(r->Actual_group()))
        return valueBits(ec->VpiValue(), n, bits);
    const operation* o = any_cast<const operation*>(v);
    if (o == nullptr || o->Operands() == nullptr) return paramBits(v, n, bits);
    const VectorOfany& ops = *o->Operands();
    if (o->VpiOpType() == vpiCastOp && ops.size() == 1)
      return typedBits(ops[0], ts, n, bits);
    if (o->VpiOpType() != vpiAssignmentPatternOp) return paramBits(v, n, bits);
    if (std::vector<const range*> rs; !any_cast<const struct_typespec*>(ts) &&
                                      packedRanges(ts, rs) && rs.size() > 1) {
      std::vector<int64_t> sizes;
      for (const range* rg : rs) {
        int64_t l = 0, r = 0;
        if (!constEval(rg->Left_expr(), l) || !constEval(rg->Right_expr(), r))
          return false;
        sizes.push_back((l > r ? l - r : r - l) + 1);
      }
      int64_t all = 1;
      for (int64_t z : sizes) all *= z;
      if (all != n) return false;
      return patternBits(v, sizes, 0, n, bits);
    }
    const struct_typespec* st = any_cast<const struct_typespec*>(ts);
    if (st == nullptr || !st->VpiPacked() || st->Members() == nullptr)
      return false;
    const VectorOftypespec_member& ms = *st->Members();
    std::map<std::string, const any*, std::less<>> byName;
    const any* dflt = nullptr;
    bool tagged = false;
    for (const any* x : ops)
      if (const tagged_pattern* t = any_cast<const tagged_pattern*>(x)) {
        tagged = true;
        const std::string_view k = patternKey(t);
        if (k.empty()) return false;
        if (k == "default")
          dflt = t->Pattern();
        else if (!byName.emplace(std::string(k), t->Pattern()).second)
          return false;
      } else if (tagged) {
        return false;
      }
    if (!tagged && ops.size() != ms.size()) return false;
    std::string out;
    for (size_t i = 0; i < ms.size(); i++) {
      const typespec* mt = actualTs(ms[i]->Typespec());
      const any* mv = tagged ? nullptr : ops[i];
      bool fromDefault = false;
      if (tagged) {
        if (const auto it = byName.find(ms[i]->VpiName()); it != byName.end())
          mv = it->second;
        else
          mv = dflt, fromDefault = true;
      }
      if (mv == nullptr) return false;
      const int64_t mw = packedWidth(mt, v);
      std::string b;
      // A default of a structure member applies to its own members: of
      // a fill, the same bits.
      char c;
      if (fromDefault && packedAggregate(mt)) {
        const constant* k = any_cast<const constant*>(mv);
        if (k == nullptr || !fill(k, c) || (c != '0' && c != '1')) return false;
        b = std::string(mw, c);
      } else if (!typedBits(mv, mt, mw, b)) {
        return false;
      }
      out += b;
    }
    if (static_cast<int64_t>(out.size()) != n) return false;
    bits = out;
    return true;
  }

  // `parameter P = 8'hA5`, of no type: the type of its value (IEEE
  // 1800-2017 6.20.2), a vector of the literal's width; `n` that width.
  static bool untypedVec(const parameter* p, const any* v, int64_t& n) {
    if (!untypedParam(p)) return false;
    const constant* k = any_cast<const constant*>(v);
    char c;
    if (k == nullptr || unsized(k) || fill(k, c)) return false;
    n = declSize(k);
    return true;
  }

  // The width a sized literal is written with (`8'h12`: 8).  The
  // elaborated model may share the constant with a use of the parameter
  // and size it to that context (#4967).
  static int64_t declSize(const constant* k) {
    const std::string_view d = k->VpiDecompile();
    const size_t q = d.find('\'');
    if (q == 0 || q == std::string_view::npos) return constSize(k);
    int64_t n = 0;
    for (size_t i = 0; i < q; i++) {
      if (d[i] == '_' || d[i] == ' ') continue;
      if (!std::isdigit(static_cast<unsigned char>(d[i]))) return constSize(k);
      n = n * 10 + (d[i] - '0');
      if (n > (int64_t{1} << 20)) return constSize(k);
    }
    return n > 0 ? n : constSize(k);
  }

  // The bits of a vector parameter's value, MSB first, `n` of them: a
  // literal (a fill too), or an expression of integers at the parameters'
  // values here.  False of another value, or of X or Z bits.
  bool paramBits(const any* v, int64_t n, std::string& bits) {
    if (const constant* k = any_cast<const constant*>(v)) {
      char c;
      if (fill(k, c)) {
        if (c != '0' && c != '1') return false;
        bits = std::string(n, c);
        return true;
      }
      // A signed literal narrower than the parameter is sign-extended
      // (IEEE 1800-2017 11.8.2): `parameter [1:0] P = 1'sb1` is 2'b11.
      if (const int64_t w = k->VpiSize(); constSigned(k) && w > 0 && w < n) {
        std::string b;
        if (!constBits(k, w, b)) return false;
        bits = std::string(static_cast<size_t>(n - w), b[0]) + b;
        return true;
      }
      return constBits(k, n, bits);
    }
    // A concatenation or replication of sized literals (`{8'hA5, 8'h3C}`,
    // `{2{4'h3}}`): their bits, zero-extended or truncated to n (it is
    // unsigned, 11.8.1).
    if (std::string b; concatBits(v, b)) {
      const int64_t w = static_cast<int64_t>(b.size());
      bits = w >= n ? b.substr(static_cast<size_t>(w - n))
                    : std::string(static_cast<size_t>(n - w), '0') + b;
      return true;
    }
    int64_t x;
    if (!intOnly(v) || !constEval(v, x)) return false;
    return valueBits("INT:" + std::to_string(x), n, bits);
  }

  // The bits of a concatenation or replication of sized literals of 0 and
  // 1 bits (and of such concatenations), or false.
  bool concatBits(const any* v, std::string& bits) {
    const operation* o = any_cast<const operation*>(v);
    if (o == nullptr || o->Operands() == nullptr) return false;
    const VectorOfany& ops = *o->Operands();
    auto part = [&](const any* x, std::string& b) {
      if (const constant* k = any_cast<const constant*>(x)) {
        const std::string_view d = k->VpiDecompile();
        // Of a size: an unsized literal has no width in a concatenation.
        if (k->VpiSize() <= 0 || d.find('\'') == std::string_view::npos ||
            d.find('\'') == 0)
          return false;
        return constBits(k, k->VpiSize(), b);
      }
      return concatBits(x, b);
    };
    bits.clear();
    if (o->VpiOpType() == vpiConcatOp) {
      for (const any* x : ops) {
        std::string b;
        if (!part(x, b)) return false;
        bits += b;
      }
      return !bits.empty();
    }
    if (o->VpiOpType() == vpiMultiConcatOp && ops.size() == 2) {
      int64_t r = 0;
      std::string b;
      if (!constEval(ops[0], r) || r < 1 || r > 4096 || !part(ops[1], b))
        return false;
      for (int64_t i = 0; i < r; i++) bits += b;
      return true;
    }
    return false;
  }

  static std::string bitsLiteral(const std::string& bits, bool scalar) {
    return scalar ? "'" + bits + "'" : "\"" + bits + "\"";
  }

  // A parameter's value where the definition keeps an expression of no
  // literal value (a replication, a pattern, a cast): the one value of
  // the elaborated instances, reduced.
  bool elabParamBits(const std::string& raw, const typespec* ts, int64_t n,
                     std::string& bits) {
    if (m_module == nullptr) return false;
    const auto it = m_elabByDef.find(std::string(m_module->VpiDefName()));
    if (it == m_elabByDef.end() || it->second.empty()) return false;
    std::set<std::string> vs;
    for (const module_inst* m : it->second) {
      std::string b;
      bool found = false;
      if (m->Param_assigns())
        for (const param_assign* pa : *m->Param_assigns())
          if (pa->Lhs() && pa->Lhs()->VpiName() == raw) {
            if ((any_cast<const constant*>(pa->Rhs()) == nullptr &&
                 !packedAggregate(ts)) ||
                !typedBits(pa->Rhs(), ts, n, b))
              return false;
            found = true;
          }
      if (!found) return false;
      vs.insert(b);
    }
    if (vs.size() != 1) return false;
    bits = *vs.begin();
    return true;
  }

  // A value of integers (`-8'sd3`, `2 * 3`) that reads no parameter of
  // the module (whose value an instance may set) as the n bits of its
  // two's complement value, as an assignment to n bits truncates it.
  bool intParamBits(const any* v, int64_t n, std::string& bits) const {
    int64_t x = 0;
    if (n < 1 || n > 62 || readsModuleParam(v) || !constEval(v, x))
      return false;
    bits.assign(static_cast<size_t>(n), '0');
    for (int64_t i = 0; i < n; i++)
      if ((static_cast<uint64_t>(x) >> i) & 1) bits[n - 1 - i] = '1';
    return true;
  }

  // `parameter logic [7:0] P = 8'hA5`: `P : std_logic_vector(7 downto 0)
  // := "10100101"`, an object of its type.  Its bounds are constants that
  // no parameter changes.
  template <typename Declare>
  std::string vecParam(const param_assign* pa, const parameter* p,
                       const typespec* ts, int64_t untypedWidth,
                       Declare& declare) {
    if (ts == nullptr) {
      // Of no type: an unsigned vector of its value's width.
      const constant* k = any_cast<const constant*>(pa->Rhs());
      if (constSigned(k)) refuse(p, "signed parameter of a vector type");
      const int64_t n = untypedWidth;
      std::string bits;
      if (!paramBits(k, n, bits))
        refuse(p, "parameter whose value is not a constant of 0 and 1 bits");
      const std::string raw(p->VpiName());
      declare(p, raw);
      const std::string vn = vname(raw);
      Shape sh;
      sh.width = "1";
      std::string t = "std_logic";
      if (n > 1) {
        sh.k = Shape::Vec;
        sh.width = vn + "'length";
        t = "std_logic_vector(" + std::to_string(n - 1) + " downto 0)";
      }
      m_vecParams.insert(p);
      m_paramByName[raw] = p;
      if (n <= 62) m_paramValues[p] = std::stoll(bits, nullptr, 2);
      addObj(p, vn, sh, t, nullptr);
      m_objs[p].sgn = false;
      m_objByName[raw].sgn = false;
      if (n > 1) {
        m_downto[vn] = true;
        m_widths[vn] = n;
        m_bounds[vn] = {0, n - 1};
      }
      return vn + " : " + t + " := " + bitsLiteral(bits, n == 1);
    }
    const VectorOfrange* rs = nullptr;
    if (const logic_typespec* lt = any_cast<const logic_typespec*>(ts))
      rs = lt->Ranges();
    else if (const bit_typespec* bt = any_cast<const bit_typespec*>(ts))
      rs = bt->Ranges();
    else if (rangedInt(ts))
      rs = any_cast<const int_typespec*>(ts)->Ranges();
    // Of more than one dimension (`logic [7:0][3:0] X`): one vector of all
    // its bits, as a signal of them (pdims); a select of it is a slice.
    if (rs && rs->size() > 1)
      for (const range* rg : *rs)
        if (readsModuleParam(rg->Left_expr()) ||
            readsModuleParam(rg->Right_expr()))
          refuse(p, "parameter whose width is a parameter");
    // Of no type and a signed range (`parameter signed [7:0] P`): a
    // signed vector, of its bits.
    if (tsSigned(ts) && !rangedInt(ts))
      refuse(p, "signed parameter of a vector type");
    int64_t n = 1;
    if (packedAggregate(ts) || vecEnum(ts)) {
      n = packedWidth(ts, p);
    } else if (rs && rs->size() > 1) {
      pdims(ts, p);  // refuses bounds that are not constant
      n = widthOf(ts);
    } else if (rs && !rs->empty()) {
      const range* rg = rs->front();
      if (readsModuleParam(rg->Left_expr()) ||
          readsModuleParam(rg->Right_expr()))
        refuse(p, "parameter whose width is a parameter");
      int64_t l = 0, r = 0;
      if (!vecBounds(ts, l, r))
        refuse(p, "parameter of bounds that are not constant");
      n = (l > r ? l - r : r - l) + 1;
    }
    std::string bits;
    const std::string raw(p->VpiName());
    if (!typedBits(pa->Rhs(), ts, n, bits) &&
        !intParamBits(pa->Rhs(), n, bits) && !elabParamBits(raw, ts, n, bits))
      refuse(p, "parameter whose value is not a constant of 0 and 1 bits");
    declare(p, raw);
    const std::string vn = vname(raw);
    Shape sh;
    const std::string t = vhdlType(ts, p, sh, vn);
    m_vecParams.insert(p);
    m_paramByName[raw] = p;
    if (n <= 62) m_paramValues[p] = std::stoll(bits, nullptr, 2);
    addObj(p, vn, sh, t, ts);
    return vn + " : " + t + " := " + bitsLiteral(bits, sh.k == Shape::Bit);
  }

  // An integer parameter in an expression: its name, or the value of a
  // `$unit` one, which no declaration of the entity could name in its
  // ports.
  std::string paramText(const parameter* p) const {
    if (m_unitInts.count(p)) {
      const int64_t v = m_paramValues.at(p);
      return v < 0 ? "(" + std::to_string(v) + ")" : std::to_string(v);
    }
    return vname(p->VpiName());
  }

  const parameter* paramOf(const any* e) const {
    if (const ref_obj* r = any_cast<const ref_obj*>(e))
      if (e->UhdmType() == uhdmref_obj) {
        if (const parameter* p =
                any_cast<const parameter*>(r->Actual_group())) {
          // The definition may bind a parameter of the module to the
          // `$unit` parameter of its name, which the module's hides.
          if (p->VpiParent() == m_design)
            if (const auto it = m_paramByName.find(std::string(p->VpiName()));
                it != m_paramByName.end() && it->second != p)
              return it->second;
          return pkgVecParam(p) ? nullptr : p;
        }
        // The definition's reference may be unbound: by name.  Of a
        // package, a reference to its parameter is bound to its value.
        if (r->Actual_group() == nullptr ||
            (m_module == nullptr && any_cast<const expr*>(r->Actual_group()) &&
             objOf(r->Actual_group()) == nullptr)) {
          auto it = m_paramByName.find(std::string(r->VpiName()));
          if (it != m_paramByName.end()) return it->second;
        }
      }
    return nullptr;
  }

  // The VHDL loop parameter a reference to a loop variable reads, or null.
  const std::string* loopVarOf(const any* e) const {
    if (const ref_obj* r = any_cast<const ref_obj*>(e))
      if (e->UhdmType() == uhdmref_obj) {
        if (const auto it = m_loopVars.find(r->Actual_group());
            it != m_loopVars.end())
          return &it->second;
        if (r->Actual_group() == nullptr)
          if (const auto it = m_loopVarByName.find(std::string(r->VpiName()));
              it != m_loopVarByName.end())
            return &it->second;
      }
    return nullptr;
  }

  // The loop parameters an expression of integers reads; false when it
  // is not monotonic in them (an operator other than + - and * of a
  // constant).
  bool loopParams(const any* e, std::set<std::string>& ks) const {
    if (e == nullptr) return true;
    if (const std::string* k = loopVarOf(e)) {
      ks.insert(*k);
      return true;
    }
    if (const operation* o = any_cast<const operation*>(e)) {
      std::set<std::string> in;
      bool ok = true;
      if (o->Operands())
        for (const any* a : *o->Operands()) ok = loopParams(unTag(a), in) && ok;
      if (!in.empty()) {
        switch (o->VpiOpType()) {
          case vpiAddOp:
          case vpiSubOp:
          case vpiMinusOp:
          case vpiPlusOp:
            break;
          case vpiMultOp: {
            int64_t c = 0;
            const auto& ops = *o->Operands();
            if (!(ops.size() == 2 &&
                  (constEval(ops[0], c) || constEval(ops[1], c))))
              ok = false;
            break;
          }
          default:
            ok = false;
        }
      }
      ks.insert(in.begin(), in.end());
      return ok;
    }
    return true;
  }

  // Whether an index of integers is, at every value of the loop
  // parameters it reads, within lo..hi: it reads none (a constant, as
  // before), or is monotonic in them and within at the ends of their
  // ranges.
  bool loopIndexIn(const any* e, int64_t lo, int64_t hi) const {
    std::set<std::string> ks;
    if (!loopParams(e, ks)) return false;
    if (ks.empty()) return true;
    std::vector<std::string> kv(ks.begin(), ks.end());
    for (const std::string& k : kv)
      if (!m_loopRange.count(k)) return false;
    if (kv.size() > 4) return false;
    bool ok = true;
    for (size_t c = 0; ok && c < (size_t{1} << kv.size()); c++) {
      for (size_t i = 0; i < kv.size(); i++) {
        const auto& r = m_loopRange.at(kv[i]);
        m_loopBind[kv[i]] = (c >> i) & 1 ? r.second : r.first;
      }
      int64_t v = 0;
      ok = constEval(e, v) && v >= lo && v <= hi;
    }
    m_loopBind.clear();
    return ok;
  }

  // The integer that a select of a loop variable, a genvar or a parameter
  // of an integer value selects (`i[3:0]`, `j[i]`, `P[7:0]`): its VHDL
  // name (a loop parameter, a generic or a constant), or empty.  `loop`
  // tells a loop's.
  std::string intSelBase(const any* e, bool* loop = nullptr,
                         const parameter** param = nullptr) const {
    const any* a = nullptr;
    if (const bit_select* b = any_cast<const bit_select*>(e))
      a = b->Actual_group();
    else if (const part_select* p = any_cast<const part_select*>(e))
      a = p->Actual_group();
    else if (const indexed_part_select* ip =
                 any_cast<const indexed_part_select*>(e))
      a = ip->Actual_group();
    else
      return "";
    if (loop) *loop = true;
    if (a) {
      if (const auto it = m_loopVars.find(a); it != m_loopVars.end())
        return it->second;
    } else if (const auto it = m_loopVarByName.find(std::string(e->VpiName()));
               it != m_loopVarByName.end()) {
      return it->second;
    }
    if (loop) *loop = false;
    const parameter* p = any_cast<const parameter*>(a);
    if (a == nullptr)
      if (const auto it = m_paramByName.find(std::string(e->VpiName()));
          it != m_paramByName.end())
        p = it->second;
    // Of an integer value: declared, of an integer type or of none.
    if (p == nullptr || m_vecParams.count(p) || !m_paramValues.count(p))
      return "";
    const typespec* ts = actualTs(p->Typespec());
    if ((ts && !any_cast<const int_typespec*>(ts) &&
         !any_cast<const integer_typespec*>(ts)) ||
        rangedInt(ts))
      return "";
    if (param) *param = p;
    return paramText(p);
  }

  // Whether an expression reads an unsigned loop variable.
  bool readsUnsignedLoop(const any* e) const {
    std::set<std::string> ks;
    loopParams(e, ks);
    return std::any_of(ks.begin(), ks.end(), [&](const std::string& k) {
      return m_loopUnsigned.count(k) != 0;
    });
  }

  // Whether an expression reads a loop parameter.
  bool readsLoop(const any* e) const {
    std::set<std::string> ks;
    loopParams(e, ks);
    return !ks.empty();
  }

  // Whether an expression is of integers only: unsized literals,
  // parameters and loop variables, and operations of them.
  bool intOnly(const any* e) const {
    if (e == nullptr) return false;
    if (const constant* k = any_cast<const constant*>(e)) return unsized(k);
    if (const parameter* p = paramOf(e)) return !m_vecParams.count(p);
    if (loopVarOf(e)) return true;
    if (const operation* o = any_cast<const operation*>(e)) {
      switch (o->VpiOpType()) {
        case vpiMinusOp:
        case vpiPlusOp:
        case vpiAddOp:
        case vpiSubOp:
        case vpiMultOp:
        case vpiDivOp:
        case vpiModOp:
        case vpiConditionOp:
          break;
        default:
          return false;
      }
      if (o->Operands())
        for (const any* a : *o->Operands())
          if (!intOnly(a)) return false;
      return true;
    }
    if (const sys_func_call* f = any_cast<const sys_func_call*>(e))
      return f->VpiName() == "$clog2";
    return false;
  }

  // The value of an expression of integers, with the parameters at their
  // values here (their defaults).
  bool constEval(const any* e, int64_t& v) const {
    if (e == nullptr) return false;
    if (const std::string* k = loopVarOf(e)) {
      const auto it = m_loopBind.find(*k);
      if (it == m_loopBind.end()) return false;
      v = it->second;
      return true;
    }
    if (const constant* k = any_cast<const constant*>(e)) {
      std::string_view s = k->VpiValue();
      auto colon = s.find(':');
      if (colon == std::string_view::npos) return false;
      std::string_view kind = s.substr(0, colon), d = s.substr(colon + 1);
      try {
        if (kind == "UINT" || kind == "INT" || kind == "DEC") {
          v = std::stoll(std::string(d));
          return true;
        }
        if (kind == "BIN" && d.find_first_not_of("01") == std::string::npos &&
            d.size() < 63) {
          v = std::stoll(std::string(d), nullptr, 2);
          return true;
        }
        if (kind == "HEX" && d.size() < 15 &&
            d.find_first_not_of("0123456789abcdefABCDEF") ==
                std::string_view::npos) {
          v = std::stoll(std::string(d), nullptr, 16);
          return true;
        }
      } catch (...) {
        return false;
      }
      return false;
    }
    if (const enum_const* c = enumOf(e)) {
      std::string bits;
      if (!valueBits(c->VpiValue(), 62, bits)) return false;
      v = std::stoll(bits, nullptr, 2);
      return true;
    }
    if (const parameter* p = paramOf(e)) {
      auto it = m_paramValues.find(p);
      if (it != m_paramValues.end()) {
        v = it->second;
        return true;
      }
      return false;
    }
    if (const operation* o = any_cast<const operation*>(e)) {
      std::vector<int64_t> x;
      if (o->Operands())
        for (const any* a : *o->Operands()) {
          int64_t y;
          if (!constEval(a, y)) return false;
          x.push_back(y);
        }
      auto need = [&](size_t n) { return x.size() == n; };
      switch (o->VpiOpType()) {
        case vpiMinusOp:
          if (!need(1)) return false;
          v = -x[0];
          return true;
        case vpiPlusOp:
          if (!need(1)) return false;
          v = x[0];
          return true;
        case vpiAddOp:
          if (!need(2)) return false;
          v = x[0] + x[1];
          return true;
        case vpiSubOp:
          if (!need(2)) return false;
          v = x[0] - x[1];
          return true;
        case vpiMultOp:
          if (!need(2)) return false;
          v = x[0] * x[1];
          return true;
        case vpiDivOp:
          if (!need(2) || x[1] == 0) return false;
          v = x[0] / x[1];
          return true;
        case vpiModOp:
          if (!need(2) || x[1] == 0) return false;
          v = x[0] % x[1];
          return true;
        default:
          return false;
      }
    }
    if (const sys_func_call* f = any_cast<const sys_func_call*>(e)) {
      if (f->VpiName() != "$clog2" || f->Tf_call_args() == nullptr ||
          f->Tf_call_args()->size() != 1)
        return false;
      int64_t a;
      if (!constEval(f->Tf_call_args()->front(), a)) return false;
      v = 0;
      while ((int64_t{1} << v) < a) v++;
      return true;
    }
    return false;
  }

  // An expression of integers as a VHDL integer expression.
  std::string intex(const any* e) {
    if (e == nullptr) refuse(e, "missing expression");
    if (const constant* k = any_cast<const constant*>(e)) {
      int64_t v;
      if (!constEval(e, v)) refuse(e, "constant that is not an integer");
      if (v < INT32_MIN || v > INT32_MAX)
        refuse(e, "integer value beyond 32 bits");
      (void)k;
      return std::to_string(v);
    }
    if (const parameter* p = paramOf(e)) {
      // Of a package, of a value that is not folded (a structure): VHDL
      // would name what it does not declare.
      if (!m_vecParams.count(p) && !m_paramValues.count(p))
        refuse(e, "parameter that the translation does not declare: " +
                      std::string(p->VpiName()));
      if (!m_vecParams.count(p)) return paramText(p);
      // A vector parameter as an integer: its unsigned value, which a VHDL
      // integer holds up to 31 bits.
      const std::string vn = vname(p->VpiName());
      if (const auto w = m_widths.find(vn);
          w == m_widths.end() || w->second > 31)
        refuse(e, "parameter of more than 31 bits as an integer");
      return "to_integer(sv_u(" + vn + "))";
    }
    if (const std::string* k = loopVarOf(e)) return *k;
    if (const operation* o = any_cast<const operation*>(e)) {
      std::vector<const any*> ops;
      if (o->Operands())
        for (const any* a : *o->Operands()) ops.push_back(a);
      auto bin = [&](const char* op) {
        if (ops.size() != 2) refuse(e, "operation of an unexpected arity");
        return "(" + intex(ops[0]) + " " + op + " " + intex(ops[1]) + ")";
      };
      // A VHDL integer goes below 0 where an unsigned loop variable's 32
      // bits wrap: a difference must stay at or above 0 over the loop.
      if ((o->VpiOpType() == vpiMinusOp || o->VpiOpType() == vpiSubOp) &&
          readsUnsignedLoop(e) && !loopIndexIn(e, 0, INT32_MAX))
        refuse(e, "difference of an unsigned loop variable that may wrap");
      switch (o->VpiOpType()) {
        case vpiMinusOp:
          return "(-" + intex(ops.at(0)) + ")";
        case vpiPlusOp:
          return intex(ops.at(0));
        case vpiAddOp:
          return bin("+");
        case vpiSubOp:
          return bin("-");
        case vpiMultOp:
          return bin("*");
        case vpiDivOp:
        case vpiModOp:
          // Of an unsigned loop variable a VHDL integer would divide a
          // negative value (`(i - 1) / 2` at i = 0) where SystemVerilog
          // divides its 32 bits.
          for (const any* x : ops)
            if (readsUnsignedLoop(x))
              refuse(e, "division of an unsigned loop variable");
          return bin(o->VpiOpType() == vpiDivOp ? "/" : "rem");
        default:
          break;
      }
    }
    if (const sys_func_call* f = any_cast<const sys_func_call*>(e))
      if (f->VpiName() == "$clog2" && f->Tf_call_args() &&
          f->Tf_call_args()->size() == 1)
        return "sv_clog2(" + intex(f->Tf_call_args()->front()) + ")";
    if (!intOnly(e)) {
      // A vector value used as an integer: its unsigned value.
      return "to_integer(" + ex(e, width(e)) + ")";
    }
    refuse(e, "integer expression");
  }

  // ------------------------------------------------------------- objects

  // The object a reference names, and its shape.
  struct Obj {
    std::string name;       // VHDL name
    Shape sh;               // of the object, or of an element of an array
    bool variable = false;  // a process variable stands for it
    // An unpacked array of one dimension: its index bounds.
    bool isArray = false;
    int64_t lo = 0, hi = 0;
    // Its type: a packed structure or union names its members.
    const typespec* ts = nullptr;
    // Signed (of an array: its elements).
    bool sgn = false;
    // A packed vector of more than one dimension: its dimensions (pdims).
    std::vector<PDim> dims;
    // Of an array: the type of its elements.
    const typespec* elemTs = nullptr;
  };

  // The functions of the module: the VHDL name, the result and the
  // arguments.
  struct Fn {
    std::string raw;  // its SystemVerilog name
    std::string name;
    Obj res;
    std::vector<Obj> args;
    std::vector<bool> outs;  // of a task: the output arguments
    bool task = false;
    std::map<std::string, Obj> byName;  // its objects, by SystemVerilog name
    const task_func* decl = nullptr;
  };

  // Of a vector of constant bounds no parameter of the module sets, the
  // bounds.
  bool fixedVec(const Obj& o, int64_t& lo, int64_t& hi) const {
    const auto it = m_bounds.find(o.name);
    if (it == m_bounds.end() || o.ts == nullptr || !fixedBounds(o.ts))
      return false;
    lo = it->second.first;
    hi = it->second.second;
    return true;
  }

  // An index that reads a loop parameter, of a vector: within it.
  bool loopSafe(const Obj& o, const any* idx, int64_t below = 0,
                int64_t above = 0) const {
    if (!readsLoop(idx)) return true;
    int64_t lo = 0, hi = 0;
    if (!fixedVec(o, lo, hi)) {
      // Of generate parameters only: at the bounds here (other values of
      // the generics stop the elaboration where the index leaves).
      std::set<std::string> ks;
      loopParams(idx, ks);
      for (const std::string& k : ks)
        if (!m_genParams.count(k)) return false;
      const auto it = m_bounds.find(o.name);
      if (it == m_bounds.end()) return false;
      lo = it->second.first;
      hi = it->second.second;
    }
    return loopIndexIn(idx, lo + below, hi - above);
  }

  const Obj* objOf(const any* actual) const {
    // A copy of a package variable: the package's.
    if (const any* c = pkgVarOf(actual); c && c != actual)
      if (const auto it = m_objs.find(c); it != m_objs.end())
        return &it->second;
    return objOfC(actual);
  }
  const Obj* objOfC(const any* actual) const {
    auto it = m_objs.find(actual);
    return it == m_objs.end() ? nullptr : &it->second;
  }

  // `pk::T` of a select of a vector parameter of a package (`pk::T[i]`,
  // which the model leaves unbound): a constant of the architecture,
  // `pk_T`, of its value; null for another name.  A reference to it that
  // is not a select is bound to its value.
  const Obj* pkgParamObj(const any* e) {
    if (m_module == nullptr || m_design->AllPackages() == nullptr)
      return nullptr;
    const std::string full(e->VpiName());
    const size_t c = full.find("::");
    if (c == std::string::npos || full.find("::", c + 2) != std::string::npos)
      return nullptr;
    if (const auto it = m_objByName.find(full); it != m_objByName.end())
      return &it->second;
    const std::string pkn = full.substr(0, c), pn = full.substr(c + 2);
    const param_assign* pa = nullptr;
    for (const package* pk : *m_design->AllPackages())
      if (pk->VpiName() == pkn && pk->Param_assigns())
        for (const param_assign* x : *pk->Param_assigns())
          if (x->Lhs() && x->Lhs()->VpiName() == pn) pa = x;
    const parameter* p = pa ? any_cast<const parameter*>(pa->Lhs()) : nullptr;
    if (p == nullptr) return nullptr;
    if (const auto it = m_objs.find(p); it != m_objs.end()) return &it->second;
    const typespec* ts = actualTs(p->Typespec());
    if (!vecParamType(p, ts) || packedAggregate(ts) || vecEnum(ts))
      refuse(e, "select of a package parameter that is not a vector: " + full);
    if (tsSigned(ts))
      refuse(e, "select of a signed package parameter: " + full);
    pdims(ts, e);  // refuses bounds that are not constant
    const int64_t n = widthOf(ts);
    std::string bits;
    if (!typedBits(pa->Rhs(), ts, n, bits) && !intParamBits(pa->Rhs(), n, bits))
      refuse(e,
             "select of a package parameter whose value is not a constant of "
             "0 and 1 bits: " +
                 full);
    const std::string vn = vname(pkn) + "_" + vname(pn);
    for (const auto& [k, ob] : m_objs)
      if (lower(ob.name) == lower(vn))
        refuse(e,
               "package parameter of the name of an object of its module "
               "as a constant: " +
                   vn);
    Shape sh;
    const std::string t = vhdlType(ts, p, sh, vn);
    addObj(p, vn, sh, t, ts, false);
    m_objs[p].sgn = false;
    m_objByName[full] = m_objs[p];
    m_pkgConsts.insert(vn);
    m_pkgParamDecls += "  constant " + vn + " : " + t +
                       " := " + bitsLiteral(bits, sh.k == Shape::Bit) + ";\n";
    return &m_objs[p];
  }

  // A vector parameter of a package that a module reads (`pk::U`, bound
  // to it): a constant of the architecture (pkgParamObj), not a generic.
  bool pkgVecParam(const parameter* p) const {
    if (m_module == nullptr || p == nullptr ||
        any_cast<const package*>(p->VpiParent()) == nullptr)
      return false;
    const typespec* ts = actualTs(p->Typespec());
    return vecParamType(p, ts) && !packedAggregate(ts) && !vecEnum(ts) &&
           !tsSigned(ts);
  }

  const Obj& refObj(const any* e) {
    const any* a = nullptr;
    if (const ref_obj* r = any_cast<const ref_obj*>(e)) a = r->Actual_group();
    if (const bit_select* b = any_cast<const bit_select*>(e))
      a = b->Actual_group();
    if (const part_select* p = any_cast<const part_select*>(e))
      a = p->Actual_group();
    if (const indexed_part_select* p = any_cast<const indexed_part_select*>(e))
      a = p->Actual_group();
    const Obj* o = a ? objOf(a) : nullptr;
    // In a function, its own name is its result.
    if (o == nullptr && m_fnCur && e->VpiName() == m_fnCur->raw)
      o = &m_fnCur->res;
    // An argument declared apart from the header may be unbound.
    if (o == nullptr && m_fnCur && a == nullptr)
      if (const auto it = m_fnCur->byName.find(std::string(e->VpiName()));
          it != m_fnCur->byName.end())
        o = &it->second;
    // The definition's reference may be unbound: by name.  Of a package, a
    // reference to its parameter is bound to its value.
    if (o == nullptr &&
        (a == nullptr || (m_module == nullptr && any_cast<const expr*>(a)))) {
      auto it = m_objByName.find(std::string(e->VpiName()));
      if (it != m_objByName.end()) o = &it->second;
    }
    if (o == nullptr) {
      // A port's net is the port.
      if (a)
        if (const auto it = m_netOfName.find(lower(a->VpiName()));
            it != m_netOfName.end())
          o = objOf(it->second);
    }
    // A VHDL pure function reads no signal.
    if (o == nullptr && a && m_fnCur && pkgVarOf(a))
      refuse(e, std::string(m_fnCur->task ? "task" : "function") +
                    " that reads or writes a package variable: " +
                    std::string(e->VpiName()));
    if (o == nullptr && a)
      if (const auto it = m_pkgVarRefused.find(pkgVarOf(a) ? pkgVarOf(a) : a);
          it != m_pkgVarRefused.end())
        refuse(e, "reference to a package variable that is not translated (" +
                      it->second + "): " + std::string(e->VpiName()));
    if (o == nullptr &&
        (a == nullptr || pkgVecParam(any_cast<const parameter*>(a))))
      o = pkgParamObj(e);
    if (o == nullptr && a == nullptr)
      if (const auto it = m_genNetWhy.find(std::string(e->VpiName()));
          it != m_genNetWhy.end())
        refuse(e, it->second);
    if (o == nullptr)
      refuse(e, "reference to an object that is not a signal: " +
                    std::string(e->VpiName()) +
                    (a ? std::string(" (") + UhdmName(a->UhdmType()) + ")"
                       : std::string(" (unbound)")));
    // A VHDL pure function reads no signal (and a concurrent statement is
    // sensitive only to the signals of its own expression).
    if (m_fnCur && !m_fnNames.count(o->name) && !m_pkgConsts.count(o->name))
      refuse(e, std::string(m_fnCur->task ? "task" : "function") +
                    " that reads or writes a signal of its module: " +
                    std::string(e->VpiName()));
    return *o;
  }

  std::string nameOf(const Obj& o) const {
    if (m_procVars.count(o.name)) return varName(o.name);
    return o.name;
  }

  // The process variable of a signal: `v_x`, or `\v_out\` for the
  // extended identifier `\out\`.
  static std::string varName(const std::string& n) {
    if (!n.empty() && n.front() == '\\') return "\\v_" + n.substr(1);
    return "v_" + n;
  }

  // An element of an array, `a(3)` or `a(to_integer(i))`.  A signal index
  // must stay in the array: a ref of a constant width whose every value is
  // an index of the array (VHDL stops at an index out of range, where
  // SystemVerilog reads X and drops a write).  At an unknown (X) index a
  // write is dropped: `guard`, for a write, gets the test that the index is
  // known; a read gives the element 0 where SystemVerilog gives X, a
  // difference in simulation only (docs/translate.md).
  std::string element(const Obj& o, const std::string& n, const any* idx,
                      const any* at, std::string* guard) {
    if (intOnly(idx) && readsLoop(idx)) {
      if (!loopIndexIn(idx, o.lo, o.hi))
        refuse(at, "array index of a loop that may be out of range");
      return n + "(" + intex(idx) + ")";
    }
    if (intOnly(idx)) {
      int64_t v = 0;
      if (!constEval(idx, v) || v < o.lo || v > o.hi)
        refuse(at, "array index out of range");
      return n + "(" + std::to_string(v) + ")";
    }
    const int64_t w = constWidth(idx);
    if (w < 1 || w > 30) refuse(at, "array index of a width that is not known");
    if (o.lo != 0 || o.hi < (int64_t{1} << w) - 1)
      refuse(at, "array index that may be out of range");
    const std::string i = ex(idx, std::to_string(w));
    if (guard) *guard = "sv_known(" + i + ")";
    return n + "(to_integer(" + i + "))";
  }

  static std::string elemWidth(const Obj& o) {
    return o.sh.k == Shape::Bit ? "1" : o.sh.width;
  }

  // A member of a packed structure or union, `s.f` or `s.f[i]`, `s.f[l:r]`:
  // the bits [hi:lo] of the vector that stands for `s`.  Of an element of
  // an array of them, `a[i].f`: the bits of the element at `idx`.
  struct Member {
    const Obj* base = nullptr;
    int64_t hi = 0, lo = 0;
    bool bit = false;  // a member of one bit that is not a vector: std_logic
    const any* idx = nullptr;      // the index of the element
    const any* at = nullptr;       // its select
    bool whole = false;            // a flattened interface member, all of it
    const typespec* ts = nullptr;  // its type, of a whole member
  };

  // A select `[i]`, `[l:r]` of the member [m.hi:m.lo] of type `mts`.
  void memberSelect(Member& m, const typespec* mts, const any* x,
                    const any* e) {
    int64_t l = 0, r = 0;
    if (m.bit || !vecBounds(mts, l, r))
      refuse(e, "select of a member that is not a vector");
    if (!pdims(mts, e).empty())
      refuse(e, "select of a member of more than one dimension");
    auto at = [&](int64_t k, int64_t& b) {
      if (k < std::min(l, r) || k > std::max(l, r)) return false;
      b = m.lo + (l >= r ? k - r : r - k);
      return true;
    };
    int64_t a = 0, b = 0, hiBit = 0, loBit = 0;
    if (const bit_select* bs = any_cast<const bit_select*>(x)) {
      if (!intOnly(bs->VpiIndex()) || !constEval(bs->VpiIndex(), a) ||
          readsModuleParam(bs->VpiIndex()) || !at(a, loBit))
        refuse(e, "select of a member at an index that is not constant");
      m.hi = m.lo = loBit;
      m.bit = true;
    } else {
      const part_select* ps = any_cast<const part_select*>(x);
      if (!intOnly(ps->Left_range()) || !intOnly(ps->Right_range()) ||
          !constEval(ps->Left_range(), a) || !constEval(ps->Right_range(), b) ||
          readsModuleParam(ps->Left_range()) ||
          readsModuleParam(ps->Right_range()) || !at(a, hiBit) ||
          !at(b, loBit) || (a >= b) != (l >= r))
        refuse(e,
               "part select of a member of bounds that are not "
               "constant, or against its direction");
      m.hi = std::max(hiBit, loBit);
      m.lo = std::min(hiBit, loBit);
    }
  }

  // The members `.f.g...` and the last select of the path `el` from its
  // element `from`, of a packed structure or union of type `ts` whose bits
  // are [m.hi:m.lo]: narrows m to those of the member.
  void memberPath(Member& m, const typespec* ts, const VectorOfany& el,
                  size_t from, const any* e) {
    for (size_t i = from; i < el.size(); i++) {
      const any* x = el[i];
      const bool last = i + 1 == el.size();
      const bool sel =
          x->UhdmType() == uhdmbit_select || x->UhdmType() == uhdmpart_select;
      if (x->UhdmType() != uhdmref_obj && !(last && sel))
        refuse(e, "select of a member that is not the last of its path");
      const VectorOftypespec_member* ms = nullptr;
      const bool isUnion = any_cast<const union_typespec*>(ts) != nullptr;
      if (const struct_typespec* st = any_cast<const struct_typespec*>(ts))
        ms = st->Members();
      else if (const union_typespec* ut = any_cast<const union_typespec*>(ts))
        ms = ut->Members();
      else
        refuse(e, "member of a value that is not a structure or a union");
      // The members from the most significant: the last is at bit 0.
      const typespec* mts = nullptr;
      int64_t below = 0;
      bool found = false;
      if (ms)
        for (auto it = ms->rbegin(); it != ms->rend(); ++it) {
          const typespec* t = actualTs((*it)->Typespec());
          if ((*it)->VpiName() == x->VpiName()) {
            mts = t;
            found = true;
            break;
          }
          if (!isUnion) below += packedWidth(t, e);
        }
      if (!found)
        refuse(e, "member that the type does not have: " +
                      std::string(x->VpiName()));
      const int64_t w = packedWidth(mts, e);
      m.lo += below;
      m.hi = m.lo + w - 1;
      bool scalar = true;
      if (mts) rangeOf(mts, e, &scalar);
      m.bit = scalar && any_cast<const struct_typespec*>(mts) == nullptr &&
              any_cast<const union_typespec*>(mts) == nullptr;
      ts = mts;
      m.ts = sel ? nullptr : mts;
      if (!sel) continue;
      memberSelect(m, mts, x, e);
    }
  }
  // Refuses a path that names no member of a structure, by what its
  // first element names: an instance (a VHDL entity's objects are not
  // visible outside it, and only ports and signals are translated), a
  // generate block of no name, the module or another (an upward or
  // absolute path), else a path of no translation.
  [[noreturn]] void hierRefuse(const any* e) {
    const hier_path* hp = any_cast<const hier_path*>(e);
    const std::string path(e->VpiName());
    const VectorOfany* el = hp ? hp->Path_elems() : nullptr;
    const std::string first =
        el && !el->empty() ? std::string(el->front()->VpiName()) : "";
    if (m_module && m_module->Ref_modules())
      for (const ref_module* rm : *m_module->Ref_modules())
        if (rm->VpiName() == first)
          refuse(e, "hierarchical reference into an instance: " + path);
    if (!m_genPath.empty())
      refuse(e, "hierarchical reference in a generate block: " + path);
    if (first.rfind("genblk", 0) == 0)
      refuse(e, "hierarchical reference into a generate block of no name: " +
                    path);
    if (m_design->AllModules())
      for (const module_inst* d : *m_design->AllModules())
        if (unitName(d->VpiDefName()) == first)
          refuse(e, "upward or absolute hierarchical reference: " + path);
    refuse(e, "hierarchical reference: " + path);
  }

  Member member(const any* e) {
    if (const any* k = ifcRef(e)) {
      Member m;
      m.base = &m_objs.at(k);
      m.bit = m.base->sh.k == Shape::Bit;
      m.hi = packedWidth(m.base->ts, e) - 1;
      const VectorOfany& el = *any_cast<const hier_path*>(e)->Path_elems();
      const any* x = el.at(1);
      if (x->UhdmType() == uhdmref_obj && el.size() == 2) {
        m.whole = true;
        m.ts = m.base->ts;
        return m;
      }
      // `b.m.f...`: of the member's vector, the bits of its field.
      if (x->UhdmType() == uhdmref_obj) {
        if (any_cast<const struct_typespec*>(m.base->ts) == nullptr &&
            any_cast<const union_typespec*>(m.base->ts) == nullptr)
          refuse(e,
                 "member of an interface member that is not a structure "
                 "or a union");
        m.lo = 0;
        memberPath(m, m.base->ts, el, 2, e);
        return m;
      }
      // Of a member [n:0]: its bits are its indexes.
      int64_t l = 0, r = 0;
      if (m.bit || !vecBounds(m.base->ts, l, r) || r != 0 || l < r)
        refuse(e, "select of an interface member that is not a vector [n:0]");
      memberSelect(m, m.base->ts, x, e);
      return m;
    }
    const hier_path* hp = any_cast<const hier_path*>(e);
    if (hp == nullptr || hp->Path_elems() == nullptr ||
        hp->Path_elems()->size() < 2)
      hierRefuse(e);
    const VectorOfany& el = *hp->Path_elems();
    const bit_select* elem = any_cast<const bit_select*>(el.front());
    if (el.front()->UhdmType() != uhdmref_obj && elem == nullptr) hierRefuse(e);
    Member m;
    // A path from an interface, an instance or a scope stays a refusal.
    try {
      m.base = &refObj(el.front());
    } catch (const Refusal&) {
      hierRefuse(e);
    }
    if (m.base->isArray != (elem != nullptr)) {
      if (elem) refuse(e, "member of a select of a vector");
      refuse(e, "member of an element of an array");
    }
    const typespec* ts = elem ? m.base->elemTs : m.base->ts;
    if (elem) {
      m.idx = elem->VpiIndex();
      m.at = elem;
    }
    if (any_cast<const struct_typespec*>(ts) == nullptr &&
        any_cast<const union_typespec*>(ts) == nullptr)
      hierRefuse(e);
    m.lo = 0;
    m.hi = packedWidth(ts, e) - 1;
    memberPath(m, ts, el, 1, e);
    return m;
  }

  // `guard`, of a write: the test that the element's index is known.
  std::string memberText(const Member& m, const std::string& n,
                         std::string* guard = nullptr) {
    if (m.whole) return n;
    const std::string b = m.idx ? element(*m.base, n, m.idx, m.at, guard) : n;
    if (m.bit) return b + "(" + std::to_string(m.lo) + ")";
    return b + "(" + std::to_string(m.hi) + " downto " + std::to_string(m.lo) +
           ")";
  }

  static std::string memberWidth(const Member& m) {
    return std::to_string(m.hi - m.lo + 1);
  }

  // ------------------------------------------- packed arrays (pdims)

  // A sum of a constant and of VHDL integer terms.
  struct Lin {
    int64_t c = 0;
    std::vector<std::string> t;
    bool literal() const { return t.empty(); }
    std::string text() const {
      std::string r;
      for (const std::string& x : t) r += (r.empty() ? "" : " + ") + x;
      if (r.empty()) return std::to_string(c);
      if (c != 0) r += (c > 0 ? " + " : " - ") + std::to_string(c > 0 ? c : -c);
      return r;
    }
  };

  // Adds to `lo` the offset of the index of the dimension `d` of elements
  // of `e` bits: of value v (isConst), or of the VHDL integer text x.
  static void addPos(Lin& lo, const PDim& d, bool isConst, int64_t v,
                     const std::string& x, const std::string& e) {
    if (isConst && d.fixed && std::all_of(e.begin(), e.end(), ::isdigit)) {
      lo.c += (d.down() ? v - d.rv : d.rv - v) * std::stoll(e);
      return;
    }
    const std::string i = isConst ? std::to_string(v) : x;
    const std::string pos = d.down()
                                ? (d.r == "0" ? i : "(" + i + " - " + d.r + ")")
                                : "(" + d.r + " - " + i + ")";
    lo.t.push_back(e == "1" ? pos : pos + " * " + e);
  }

  // An index of a packed dimension, of `below` indices under it and
  // `above` over it in the select: 1 a constant (its value v), 2 an
  // integer of parameters or of loop parameters (its VHDL text), 0 a
  // signal.  Refuses a constant out of the dimension, and a loop that may
  // leave it.
  int pidx(const any* idx, const PDim& d, const any* at, int64_t& v,
           std::string& t, int64_t below = 0, int64_t above = 0) {
    const int64_t lo = std::min(d.lv, d.rv), hi = std::max(d.lv, d.rv);
    auto inDim = [&](int64_t x) {
      if (d.fixed && (x - below < lo || x + above > hi))
        refuse(at, "select beyond a dimension of a packed array");
    };
    if (intOnly(idx)) {
      if (readsLoop(idx)) {
        bool ok = d.fixed;
        if (!ok) {
          // Of generate parameters only: at the bounds here (other values
          // of the generics stop the elaboration where the index leaves).
          std::set<std::string> ks;
          loopParams(idx, ks);
          ok = true;
          for (const std::string& k : ks) ok = ok && m_genParams.count(k);
        }
        if (!ok || !loopIndexIn(idx, lo + below, hi - above))
          refuse(at, "select of a packed array of a loop that may leave it");
        t = intex(idx);
        return 2;
      }
      if (!readsModuleParam(idx) && constEval(idx, v)) {
        inDim(v);
        return 1;
      }
      t = intex(idx);
      return 2;
    }
    if (any_cast<const constant*>(idx) && constEval(idx, v)) {
      inDim(v);
      return 1;
    }
    return 0;
  }

  // A select of a packed vector of more than one dimension (pdims): the
  // bits [lo + w - 1 : lo] of the one VHDL vector of its bits.  At an
  // index of a signal (`sig`, of the dimensions `sigDim`), lo is the
  // offset of the other indices, and a function reads the bits (pkRead).
  struct PSel {
    const Obj* o = nullptr;
    Lin lo;
    std::string w;
    bool bit = false;
    std::vector<const any*> sig;
    std::vector<size_t> sigDim;
    std::string hi() const {
      if (lo.literal() && std::all_of(w.begin(), w.end(), ::isdigit))
        return std::to_string(lo.c + std::stoll(w) - 1);
      return lo.text() + " + " + w + " - 1";
    }
  };

  // Whether `x`, an expression of the selects of the var_select `v`, is a
  // slice of v's object, not an index.
  static bool sliceOf(const any* x, const any* v) {
    return (x->UhdmType() == uhdmpart_select ||
            x->UhdmType() == uhdmindexed_part_select) &&
           x->VpiName() == v->VpiName();
  }

  // Whether `e` selects a packed vector of more than one dimension: its
  // select in `s`.
  bool psel(const any* e, PSel& s) {
    std::vector<const any*> idx;
    const any* last = nullptr;
    switch (e ? e->UhdmType() : 0) {
      case uhdmbit_select:
        idx.push_back(any_cast<const bit_select*>(e)->VpiIndex());
        break;
      case uhdmpart_select:
      case uhdmindexed_part_select:
        last = e;
        break;
      case uhdmvar_select:
        if (const VectorOfexpr* xs = any_cast<const var_select*>(e)->Exprs())
          for (const any* x : *xs) {
            if (last) refuse(e, "select after a part select");
            // A slice of the array names it (`a[1][7:4]`); a part select of
            // another object is an index (`a[0][sel[1:0]]`).
            if (sliceOf(x, e))
              last = x;
            else
              idx.push_back(x);
          }
        break;
      default:
        return false;
    }
    const Obj& o = refObj(e);
    if (o.dims.empty() || o.isArray) return false;
    s.o = &o;
    const std::vector<PDim>& ds = o.dims;
    if (idx.size() + (last ? 1 : 0) > ds.size())
      refuse(e, "select of more dimensions than its packed array has");
    for (size_t k = 0; k < idx.size(); k++) {
      int64_t v = 0;
      std::string t;
      const int kind = pidx(idx[k], ds[k], e, v, t);
      if (kind == 0) {
        s.sig.push_back(idx[k]);
        s.sigDim.push_back(k);
      } else {
        addPos(s.lo, ds[k], kind == 1, v, t, elemBits(ds, k));
      }
    }
    const size_t k = idx.size();
    if (last == nullptr) {
      s.w = elemBits(ds, static_cast<int>(k) - 1);
      s.bit = k == ds.size();
      return true;
    }
    const PDim& d = ds[k];
    const std::string e1 = elemBits(ds, k);
    auto times = [&](const std::string& n) {
      if (std::all_of(n.begin(), n.end(), ::isdigit) &&
          std::all_of(e1.begin(), e1.end(), ::isdigit))
        return std::to_string(std::stoll(n) * std::stoll(e1));
      return e1 == "1" ? n : "(" + n + " * " + e1 + ")";
    };
    if (const part_select* p = any_cast<const part_select*>(last)) {
      int64_t a = 0, b = 0;
      std::string ta, tb;
      const int ka = pidx(p->Left_range(), d, e, a, ta),
                kb = pidx(p->Right_range(), d, e, b, tb);
      if (ka == 0 || kb == 0)
        refuse(e, "part select of bounds that are not constant");
      if (ka == 1 && kb == 1) {
        if ((a >= b) != d.down() && a != b)
          refuse(e, "part select against the direction of its vector");
        addPos(s.lo, d, true, b, "", e1);
        s.w = times(std::to_string((a > b ? a - b : b - a) + 1));
        return true;
      }
      if (ka == 1) ta = std::to_string(a);
      if (kb == 1) tb = std::to_string(b);
      addPos(s.lo, d, false, 0, tb, e1);
      s.w = times(d.down() ? "(" + ta + " - " + tb + " + 1)"
                           : "(" + tb + " - " + ta + " + 1)");
      return true;
    }
    const indexed_part_select* p = any_cast<const indexed_part_select*>(last);
    int64_t n = 0;
    if (!intOnly(p->Width_expr()) || !constEval(p->Width_expr(), n) ||
        readsModuleParam(p->Width_expr()) || n < 1)
      refuse(e, "indexed part select of a width that is not constant");
    const bool up = p->VpiIndexedPartSelectType() != vpiNegIndexed;
    // The index of the select's lowest bits, from its base: [b +: n] holds
    // b .. b+n-1, [b -: n] b-n+1 .. b; the lowest of a descending
    // dimension is the least index, of an ascending one the greatest.
    const int64_t off = d.down() ? (up ? 0 : -(n - 1)) : (up ? n - 1 : 0);
    int64_t v = 0;
    std::string t;
    const int kind =
        pidx(p->Base_expr(), d, e, v, t, up ? 0 : n - 1, up ? n - 1 : 0);
    if (kind == 0)
      refuse(e, "indexed part select of a packed array at a signal base");
    if (kind == 1)
      addPos(s.lo, d, true, v + off, "", e1);
    else
      addPos(s.lo, d, false, 0,
             off == 0 ? t
                      : "(" + t + (off > 0 ? " + " : " - ") +
                            std::to_string(off > 0 ? off : -off) + ")",
             e1);
    s.w = times(std::to_string(n));
    return true;
  }

  // The bits a select of a packed array reads, unsigned, of the VHDL
  // object `n`.  At a signal index, a function of the architecture reads
  // them: every bit is X at an unknown index, or one beyond its dimension,
  // as in SystemVerilog, where VHDL would stop.
  std::string pkRead(const PSel& s, const std::string& n) {
    if (s.sig.empty()) {
      if (s.bit) return "sv_u(" + n + "(" + s.lo.text() + "))";
      return "sv_u(" + n + "(" + s.hi() + " downto " + s.lo.text() + "))";
    }
    const Obj& o = *s.o;
    std::string key = o.name + " [";
    for (size_t d : s.sigDim) key += " " + std::to_string(d);
    key += " ] " + s.w;
    std::string fn;
    if (auto h = m_helperOf.find(key); h != m_helperOf.end()) {
      fn = h->second;
    } else {
      // Named like the package's functions: a SystemVerilog object of the
      // same name would make the translation fail to analyse, not differ.
      fn = "sv_pk" + std::to_string(m_helperOf.size());
      m_helperOf[key] = fn;
      const bool lit = std::all_of(s.w.begin(), s.w.end(), ::isdigit);
      const std::string top =
          lit ? std::to_string(std::stoll(s.w) - 1) : s.w + " - 1";
      std::string args = "x : std_logic_vector; b : integer";
      std::string body;
      for (size_t j = 0; j < s.sigDim.size(); j++) {
        const PDim& d = o.dims[s.sigDim[j]];
        const std::string i = "i" + std::to_string(j);
        args += "; " + i + " : unsigned";
        const std::string lo = d.down() ? d.r : d.l, hi = d.down() ? d.l : d.r;
        body += "    if not sv_known(" + i + ")";
        if (lo != "0") body.append(" or ").append(i).append(" < ").append(lo);
        body.append(" or ").append(i).append(" > ").append(hi);
        body += " then\n      return r;\n    end if;\n";
        Lin p;
        addPos(p, d, false, 0, "to_integer(" + i + ")",
               elemBits(o.dims, static_cast<int>(s.sigDim[j])));
        body += "    lo := lo + " + p.text() + ";\n";
      }
      m_helpers[fn] = "  function " + fn + "(" + args +
                      ") return unsigned is\n    variable r : unsigned(" + top +
                      " downto 0) := (others => 'X');\n"
                      "    variable lo : integer := b;\n  begin\n" +
                      body + "    for k in 0 to " + top +
                      " loop\n      r(k) := x(lo + k);\n    end loop;\n"
                      "    return r;\n  end function;\n";
    }
    std::string call = fn + "(" + n + ", " + s.lo.text();
    for (const any* i : s.sig) call += ", " + ex(i, width(i));
    return call + ")";
  }

  // --------------------------------------------------------- expressions

  // The self-determined width of an expression, a VHDL integer expression.
  std::string width(const any* e) {
    if (e == nullptr) refuse(e, "missing expression");
    if (intOnly(e)) return "32";
    if (const any* a = castArg(e)) return width(a);
    if (Cast c; castOf(e, c)) return c.w;
    if (const constant* k = any_cast<const constant*>(e)) {
      char c;
      if (fill(k, c)) return "1";
      return std::to_string(constSize(k));
    }
    if (const enum_const* c = enumOf(e)) return std::to_string(enumWidth(c));
    if (const func_call* fc = any_cast<const func_call*>(e))
      return fnOf(fc).res.sh.width;
    if (!intSelBase(e).empty()) {
      if (const part_select* p = any_cast<const part_select*>(e)) {
        int64_t l = 0, r = 0;
        if (constEval(p->Left_range(), l) && constEval(p->Right_range(), r) &&
            !readsModuleParam(p->Left_range()) &&
            !readsModuleParam(p->Right_range()))
          return std::to_string(l - r + 1);
        return "(" + intex(p->Left_range()) + " - " + intex(p->Right_range()) +
               " + 1)";
      }
      return "1";
    }
    if (PSel ps; psel(e, ps)) return ps.bit ? "1" : ps.w;
    switch (e->UhdmType()) {
      case uhdmhier_path:
        if (const Obj* g = genRefObj(e)) return g->sh.width;
        if (const Obj* g = xmrObj(e, false)) return g->sh.width;
        return memberWidth(member(e));
      case uhdmref_obj:
        if (refObj(e).isArray) refuse(e, "whole array");
        return refObj(e).sh.width;
      case uhdmbit_select:
        if (refObj(e).isArray) return elemWidth(refObj(e));
        return "1";
      case uhdmpart_select: {
        if (refObj(e).isArray) refuse(e, "slice of an array");
        const part_select* p = any_cast<const part_select*>(e);
        int64_t l = 0, r = 0;
        if (constEval(p->Left_range(), l) && constEval(p->Right_range(), r) &&
            !readsModuleParam(p->Left_range()) &&
            !readsModuleParam(p->Right_range()))
          return std::to_string((l > r ? l - r : r - l) + 1);
        // Not abs(): uhdm2rtlil misreads it in a width (issue filed).
        const std::string a = intex(p->Left_range()),
                          b = intex(p->Right_range());
        return "(maximum(" + a + " - " + b + ", " + b + " - " + a + ") + 1)";
      }
      case uhdmindexed_part_select: {
        const indexed_part_select* p = any_cast<const indexed_part_select*>(e);
        if (refObj(e).isArray) refuse(e, "slice of an array");
        if (!intOnly(p->Width_expr()))
          refuse(e, "indexed part select of a width that is not constant");
        // Of a value it is known to have: positive (11.5.1).
        if (int64_t n = 0; constEval(p->Width_expr(), n) && n < 1)
          refuse(e, "indexed part select of a width that is not positive");
        return intex(p->Width_expr());
      }
      default:
        break;
    }
    const operation* o = any_cast<const operation*>(e);
    if (o == nullptr) refuse(e, "expression");
    std::vector<const any*> ops;
    if (o->Operands())
      for (const any* a : *o->Operands()) ops.push_back(a);
    switch (o->VpiOpType()) {
      case vpiMinusOp:
      case vpiPlusOp:
      case vpiBitNegOp:
        return width(ops.at(0));
      case vpiNotOp:
      case vpiUnaryAndOp:
      case vpiUnaryNandOp:
      case vpiUnaryOrOp:
      case vpiUnaryNorOp:
      case vpiUnaryXorOp:
      case vpiUnaryXNorOp:
      case vpiEqOp:
      case vpiNeqOp:
      case vpiCaseEqOp:
      case vpiCaseNeqOp:
      case vpiGtOp:
      case vpiGeOp:
      case vpiLtOp:
      case vpiLeOp:
      case vpiLogAndOp:
      case vpiLogOrOp:
        return "1";
      case vpiAddOp:
      case vpiSubOp:
      case vpiMultOp:
      case vpiDivOp:
      case vpiModOp:
      case vpiBitAndOp:
      case vpiBitOrOp:
      case vpiBitXorOp:
      case vpiBitXnorOp:
        return maxw(width(ops.at(0)), width(ops.at(1)));
      case vpiLShiftOp:
      case vpiRShiftOp:
      case vpiArithLShiftOp:
      case vpiArithRShiftOp:
        return width(ops.at(0));
      case vpiConditionOp:
        return maxw(width(ops.at(1)), width(ops.at(2)));
      case vpiConcatOp: {
        std::string w;
        for (const any* a : ops) w += (w.empty() ? "" : " + ") + width(a);
        return "(" + w + ")";
      }
      case vpiMultiConcatOp: {
        if (!intOnly(ops.at(0)))
          refuse(e, "replication of a count that is not constant");
        // Of a value it is known to have: not negative (11.4.12.1).
        if (int64_t n = 0; constEval(ops.at(0), n) && n < 0)
          refuse(e, "replication of a negative count");
        return "(" + intex(ops.at(0)) + " * " + width(ops.at(1)) + ")";
      }
      case vpiAssignmentPatternOp:
        refuse(e, "assignment pattern whose type its context does not give");
      default:
        refuse(e, "operator " + std::to_string(o->VpiOpType()));
    }
  }

  // A cast `T'(x)` (IEEE 1800-2017 6.24.1) to a vector of bits: its
  // width, a VHDL integer expression, and signedness. A size cast `N'(x)`
  // keeps the signedness of x; a cast to a 2-state type makes an X or Z
  // bit 0. x is evaluated as if assigned to an object of the type.
  struct Cast {
    const any* x = nullptr;
    std::string w;
    bool sgn = false;
    bool twoState = false;
  };

  bool castOf(const any* e, Cast& c) {
    const operation* o = any_cast<const operation*>(e);
    if (o == nullptr || o->VpiOpType() != vpiCastOp) return false;
    if (o->Operands() == nullptr || o->Operands()->size() != 1)
      refuse(e, "cast of no single operand");
    c.x = o->Operands()->front();
    // A type parameter: the definition holds its default, not the
    // instance's type.
    if (const ref_typespec* rt = o->Typespec();
        rt && !rt->VpiName().empty() && m_module && m_module->Parameters())
      for (const any* x : *m_module->Parameters())
        if (x->UhdmType() == uhdmtype_parameter &&
            x->VpiName() == rt->VpiName())
          refuse(e, "cast to a type parameter: " + std::string(x->VpiName()));
    const typespec* ts = actualTs(o->Typespec());
    if (ts == nullptr) refuse(e, "cast to a type that is not known");
    // N'(x): Surelog gives an integer type of the value N.
    if (const integer_typespec* it = any_cast<const integer_typespec*>(ts);
        it && !it->VpiValue().empty()) {
      std::string bits;
      if (it->VpiValue().find(":-") != std::string_view::npos ||
          !valueBits(it->VpiValue(), 62, bits))
        refuse(e, "size cast of a size that is not a positive integer");
      const int64_t n = std::stoll(bits, nullptr, 2);
      if (n < 1 || n > (int64_t{1} << 20))
        refuse(e, "size cast of a size that is not a positive integer");
      c.w = std::to_string(n);
      c.sgn = sgn(c.x);
      return true;
    }
    // (expr)'(x): Surelog gives an int or integer type of the expression.
    const any* sizeExpr = nullptr;
    if (const integer_typespec* it = any_cast<const integer_typespec*>(ts))
      sizeExpr = it->Expr();
    else if (const int_typespec* nt = any_cast<const int_typespec*>(ts))
      sizeExpr = nt->Cast_to_expr();
    if (const any* n = sizeExpr) {
      if (!intOnly(n)) refuse(e, "size cast of a size that is not an integer");
      if (int64_t v = 0; constEval(n, v) && v < 1)
        refuse(e, "size cast of a size that is not positive");
      if (int64_t v = 0; !readsModuleParam(n) && constEval(n, v))
        c.w = std::to_string(v);
      else
        c.w = "(" + intex(n) + ")";
      c.sgn = sgn(c.x);
      return true;
    }
    if (const int64_t n = intTypeWidth(ts)) {
      c.w = std::to_string(n);
      c.sgn = tsSigned(ts);
      c.twoState = ts->UhdmType() != uhdminteger_typespec;
      return true;
    }
    const logic_typespec* lt = any_cast<const logic_typespec*>(ts);
    const bit_typespec* bt = any_cast<const bit_typespec*>(ts);
    if (lt == nullptr && bt == nullptr)
      refuse(e, "cast to a type that is not a vector of bits");
    const VectorOfrange* rs = lt ? lt->Ranges() : bt->Ranges();
    // W'(x): Surelog gives a vector type [W-1:0] of no name.
    const bool sizeCast = lt && lt->VpiName().empty() && rs &&
                          rs->size() == 1 && lt->Elem_typespec() == nullptr;
    c.twoState = bt != nullptr;
    if (sizeCast) {
      c.sgn = sgn(c.x);
      const range* r = rs->front();
      int64_t l = 0, h = 0;
      // A parameter of the module is a generic: of the instance's value.
      if (!readsModuleParam(r->Left_expr()) &&
          !readsModuleParam(r->Right_expr()) && constEval(r->Left_expr(), l) &&
          constEval(r->Right_expr(), h)) {
        c.w = std::to_string((l > h ? l - h : h - l) + 1);
      } else {
        if (!intOnly(r->Left_expr()) || !intOnly(r->Right_expr()))
          refuse(e, "size cast of a size that is not an integer");
        // [W-1:0], as Surelog gives it: W bits.
        if (int64_t z = 1; !readsModuleParam(r->Right_expr()) &&
                           constEval(r->Right_expr(), z) && z == 0)
          c.w = "(" + intex(r->Left_expr()) + " + 1)";
        else
          c.w = "(abs((" + intex(r->Left_expr()) + ") - (" +
                intex(r->Right_expr()) + ")) + 1)";
      }
      // Of a value it is known to have: positive (6.24.1).
      if (int64_t l2 = 0, h2 = 0; constEval(r->Left_expr(), l2) &&
                                  constEval(r->Right_expr(), h2) &&
                                  l2 - h2 + 1 < 1)
        refuse(e, "size cast of a size that is not positive");
      return true;
    }
    c.sgn = tsSigned(ts);
    c.w = std::to_string(packedWidth(ts, e));
    return true;
  }

  // The operand of $signed / $unsigned, or null.
  static const any* castArg(const any* e) {
    if (const sys_func_call* f = any_cast<const sys_func_call*>(e))
      if ((f->VpiName() == "$signed" || f->VpiName() == "$unsigned") &&
          f->Tf_call_args() && f->Tf_call_args()->size() == 1)
        return f->Tf_call_args()->front();
    return nullptr;
  }

  // Whether a literal is signed: an unsized decimal, or of base 's.
  static bool constSigned(const constant* k) {
    const std::string_view d = k->VpiDecompile();
    if (d.empty())
      return k->VpiConstType() == vpiDecConst ||
             k->VpiConstType() == vpiIntConst;
    const auto q = d.find('\'');
    if (q == std::string_view::npos) return k->VpiConstType() != vpiStringConst;
    return q + 1 < d.size() && (d[q + 1] == 's' || d[q + 1] == 'S');
  }

  // Whether an expression is signed (IEEE 1800-2017 11.8.1): a signed
  // object or literal, an integer parameter, $signed, or an operation of
  // signed operands.  A select, a concatenation, a relation are unsigned.
  bool sgn(const any* e) {
    if (e == nullptr) return false;
    if (Cast c; castOf(e, c)) return c.sgn;
    if (const constant* k = any_cast<const constant*>(e)) return constSigned(k);
    if (const parameter* p = paramOf(e)) {
      // Refused when signed, but of a signed range and no type.
      if (m_vecParams.count(p)) return tsSigned(actualTs(p->Typespec()));
      const typespec* ts = actualTs(p->Typespec());
      return ts == nullptr || tsSigned(ts);
    }
    if (enumOf(e)) return false;
    if (const std::string* k = loopVarOf(e)) return !m_loopUnsigned.count(*k);
    if (!intSelBase(e).empty()) return false;  // a select is unsigned
    if (const func_call* fc = any_cast<const func_call*>(e))
      return fnOf(fc).res.sgn;
    switch (e->UhdmType()) {
      case uhdmref_obj:
        return refObj(e).sgn;
      case uhdmbit_select:
        return refObj(e).isArray && refObj(e).sgn;
      case uhdmhier_path:
      case uhdmpart_select:
      case uhdmindexed_part_select:
        return false;
      default:
        break;
    }
    if (const sys_func_call* f = any_cast<const sys_func_call*>(e))
      return f->VpiName() == "$signed" || f->VpiName() == "$clog2";
    const operation* o = any_cast<const operation*>(e);
    if (o == nullptr || o->Operands() == nullptr) return false;
    const auto& ops = *o->Operands();
    switch (o->VpiOpType()) {
      case vpiPlusOp:
      case vpiMinusOp:
      case vpiBitNegOp:
      case vpiLShiftOp:
      case vpiRShiftOp:
      case vpiArithLShiftOp:
      case vpiArithRShiftOp:
        return sgn(ops.at(0));
      case vpiAddOp:
      case vpiSubOp:
      case vpiMultOp:
      case vpiDivOp:
      case vpiModOp:
      case vpiBitAndOp:
      case vpiBitOrOp:
      case vpiBitXorOp:
      case vpiBitXnorOp:
        return sgn(ops.at(0)) && sgn(ops.at(1));
      case vpiConditionOp:
        return sgn(ops.at(1)) && sgn(ops.at(2));
      default:
        return false;
    }
  }

  // `u` of `from` bits extended to `to` bits (a context is at least as
  // wide as its operands): sign-extended in a signed context.
  static std::string ext(const std::string& u, const std::string& from,
                         const std::string& to, bool s) {
    if (from == to) return u;
    if (s) return "unsigned(resize(signed(" + u + "), " + to + "))";
    return "resize(" + u + ", " + to + ")";
  }

  static std::string maxw(const std::string& a, const std::string& b) {
    if (a == b) return a;
    // Two literals: the larger.
    auto digit = [](char c) {
      return std::isdigit(static_cast<unsigned char>(c)) != 0;
    };
    auto lit = [&](const std::string& x) {
      return !x.empty() && x.size() < 10 &&
             std::all_of(x.begin(), x.end(), digit);
    };
    if (lit(a) && lit(b)) return std::stoll(a) >= std::stoll(b) ? a : b;
    return "maximum(" + a + ", " + b + ")";
  }

  static std::string resized(const std::string& u, const std::string& from,
                             const std::string& to) {
    if (from == to) return u;
    return "resize(" + u + ", " + to + ")";
  }

  // The truth of an expression: a VHDL boolean (X is false, as an if
  // takes its else branch).
  std::string cond(const any* e) {
    if (intOnly(e)) return "(" + intex(e) + " /= 0)";
    return "sv_is1(" + bit3(e) + ")";
  }

  // The one-bit value of a relation, a logical operator, or the truth of
  // a vector: '1', '0', or 'X' from an X or Z bit (an `unsigned` of one
  // bit).
  std::string bit3(const any* e) {
    if (intOnly(e)) return "sv_u(" + cond(e) + ")";
    if (const operation* o = any_cast<const operation*>(e)) {
      std::vector<const any*> ops;
      if (o->Operands())
        for (const any* a : *o->Operands()) ops.push_back(a);
      auto rel = [&](const char* fn) {
        if (intOnly(ops.at(0)) && intOnly(ops.at(1)))
          return "sv_u(" + std::string(fn) + "(" + intex(ops[0]) + ", " +
                 intex(ops[1]) + "))";
        const std::string m = maxw(width(ops[0]), width(ops[1]));
        const bool s = sgn(ops[0]) && sgn(ops[1]);
        const std::string f(fn);
        const bool ord =
            f == "sv_lt" || f == "sv_le" || f == "sv_gt" || f == "sv_ge";
        return f + (s && ord ? "s" : "") + "(" + exs(ops[0], m, s) + ", " +
               exs(ops[1], m, s) + ")";
      };
      switch (o->VpiOpType()) {
        case vpiNotOp:
          return "sv_lnot(" + bit3(ops.at(0)) + ")";
        case vpiLogAndOp:
          return "sv_land(" + bit3(ops.at(0)) + ", " + bit3(ops.at(1)) + ")";
        case vpiLogOrOp:
          return "sv_lor(" + bit3(ops.at(0)) + ", " + bit3(ops.at(1)) + ")";
        case vpiEqOp:
          return rel("sv_eq");
        case vpiNeqOp:
          return rel("sv_ne");
        case vpiCaseEqOp:
          return rel("sv_ceq");
        case vpiCaseNeqOp:
          return rel("sv_cne");
        case vpiLtOp:
          return rel("sv_lt");
        case vpiLeOp:
          return rel("sv_le");
        case vpiGtOp:
          return rel("sv_gt");
        case vpiGeOp:
          return rel("sv_ge");
        default:
          break;
      }
    }
    return "sv_truth(" + ex(e, width(e)) + ")";
  }

  // An expression as an `unsigned` of `w` bits (a VHDL integer expression):
  // its value in a context of that width, of its own signedness.
  std::string ex(const any* e, const std::string& w) {
    return exs(e, w, sgn(e));
  }

  // The same in a context whose signedness is `s` (IEEE 1800-2017 11.8.2:
  // an operand is sign-extended to the width of the context only when the
  // context is signed).
  std::string exs(const any* e, const std::string& w, bool s) {
    if (e == nullptr) refuse(e, "missing expression");
    // Of integers: a VHDL integer expression, its 32 bits extended.  In an
    // unsigned context an operation is of the context's width, its
    // operands converted to it first (IEEE 1800-2017 11.8.2): `-1` there
    // is all ones, not 32 of them zero-extended.  It is the operation of
    // vectors below; a primary is zero-extended.
    if (intOnly(e) && (s || any_cast<const operation*>(e) == nullptr))
      return std::string(s ? "sv_int(" : "sv_intu(") + intex(e) + ", " + w +
             ")";
    if (const any* a = castArg(e))
      return ext(exs(a, width(a), sgn(a)), width(a), w, s);
    if (Cast c; castOf(e, c)) {
      const std::string m = maxw(c.w, width(c.x));
      std::string v = resized(exs(c.x, m, sgn(c.x)), m, c.w);
      if (c.twoState) v = "sv_2s(" + v + ")";
      return ext(v, c.w, w, s);
    }
    if (const constant* k = any_cast<const constant*>(e)) {
      char c;
      if (fill(k, c)) {
        if (c == '0') return "to_unsigned(0, " + w + ")";
        if (c == '1') return "(not to_unsigned(0, " + w + "))";
        // 'x, 'z: every bit.
        if (c == 'x' || c == 'z')
          return std::string("unsigned'((") + w + ") - 1 downto 0 => '" +
                 static_cast<char>(std::toupper((unsigned char)c)) + "')";
        refuse(e, "literal of X or Z bits");
      }
      std::string bits;
      if (!constBits(k, constSize(k), bits) && !xzBits(k, constSize(k), bits))
        refuse(e, "literal of X or Z bits");
      return ext("unsigned'(\"" + bits + "\")", std::to_string(constSize(k)), w,
                 s);
    }
    if (const enum_const* c = enumOf(e)) return enumEx(c, e, w);
    if (const func_call* fc = any_cast<const func_call*>(e))
      return ext("sv_u(" + call(fc) + ")", fnOf(fc).res.sh.width, w, s);
    if (const std::string k = intSelBase(e); !k.empty())
      return resized(intSel(e, k), width(e), w);
    if (PSel ps; psel(e, ps))
      return resized(pkRead(ps, nameOf(*ps.o)), ps.bit ? "1" : ps.w, w);
    switch (e->UhdmType()) {
      case uhdmhier_path: {
        if (const Obj* g = genRefObj(e))
          return ext("sv_u(" + g->name + ")", g->sh.width, w, s);
        if (const Obj* g = xmrObj(e, false))
          return ext("sv_u(" + g->name + ")", g->sh.width, w, s);
        const Member m = member(e);
        return resized("sv_u(" + memberText(m, nameOf(*m.base)) + ")",
                       memberWidth(m), w);
      }
      case uhdmref_obj: {
        const Obj& o = refObj(e);
        if (o.isArray) refuse(e, "whole array");
        return ext("sv_u(" + nameOf(o) + ")", o.sh.width, w, s);
      }
      case uhdmbit_select: {
        const bit_select* b = any_cast<const bit_select*>(e);
        const Obj& o = refObj(e);
        if (o.isArray)
          return ext(
              "sv_u(" + element(o, nameOf(o), b->VpiIndex(), e, nullptr) + ")",
              elemWidth(o), w, s);
        if (o.sh.k != Shape::Vec) refuse(e, "bit select of a scalar");
        std::string bit;
        // A bit beyond the vector reads X (sv_bitsel): a loop index that
        // is not known to stay within it is a signal index.
        if (intOnly(b->VpiIndex()) && loopSafe(o, b->VpiIndex()))
          bit = nameOf(o) + "(" + intex(b->VpiIndex()) + ")";
        else
          bit = "sv_bitsel(" + nameOf(o) + ", " +
                ex(b->VpiIndex(), width(b->VpiIndex())) + ")";
        return resized("sv_u(" + bit + ")", "1", w);
      }
      case uhdmpart_select: {
        const part_select* p = any_cast<const part_select*>(e);
        const Obj& o = refObj(e);
        if (o.isArray) refuse(e, "slice of an array");
        if (!intOnly(p->Left_range()) || !intOnly(p->Right_range()))
          refuse(e, "part select of bounds that are not constant");
        if (!loopSafe(o, p->Left_range()) || !loopSafe(o, p->Right_range()))
          refuse(e, "part select of a loop that may leave the vector");
        return resized("sv_u(" + nameOf(o) + "(" +
                           sliceRange(o, p->Left_range(), p->Right_range(), e) +
                           "))",
                       width(e), w);
      }
      case uhdmindexed_part_select: {
        const indexed_part_select* p = any_cast<const indexed_part_select*>(e);
        const Obj& o = refObj(e);
        if (o.isArray) refuse(e, "slice of an array");
        if (o.sh.k != Shape::Vec) refuse(e, "part select of a scalar");
        if (!intOnly(p->Width_expr()))
          refuse(p, "indexed part select of a width that is not constant");
        // At a signal base the select may leave the vector: its bits there
        // are X, as in SystemVerilog, where VHDL would stop.
        if (!intOnly(p->Base_expr()) || !ipselSafe(o, p))
          return resized(ipsel(o, p) + "(" + nameOf(o) + ", " +
                             ex(p->Base_expr(), width(p->Base_expr())) + ")",
                         width(e), w);
        return resized("sv_u(" + nameOf(o) + "(" + indexedRange(p) + "))",
                       width(e), w);
      }
      default:
        break;
    }
    const operation* o = any_cast<const operation*>(e);
    if (o == nullptr) refuse(e, "expression");
    std::vector<const any*> ops;
    if (o->Operands())
      for (const any* a : *o->Operands()) ops.push_back(a);
    auto bin = [&](const char* op) {
      return "(" + exs(ops.at(0), w, s) + " " + op + " " +
             exs(ops.at(1), w, s) + ")";
    };
    auto one = [&](const std::string& b1) { return resized(b1, "1", w); };
    switch (o->VpiOpType()) {
      case vpiPlusOp:
        return exs(ops.at(0), w, s);
      case vpiMinusOp:
        return "sv_neg(" + exs(ops.at(0), w, s) + ")";
      case vpiBitNegOp:
        return "(not " + exs(ops.at(0), w, s) + ")";
      case vpiAddOp:
        return bin("+");
      case vpiSubOp:
        return bin("-");
      case vpiMultOp:
        return "resize(" + bin("*") + ", " + w + ")";
      case vpiDivOp:
        return std::string(s ? "sv_divs(" : "sv_div(") + exs(ops.at(0), w, s) +
               ", " + exs(ops.at(1), w, s) + ")";
      case vpiModOp:
        return std::string(s ? "sv_mods(" : "sv_mod(") + exs(ops.at(0), w, s) +
               ", " + exs(ops.at(1), w, s) + ")";
      case vpiBitAndOp:
        return bin("and");
      case vpiBitOrOp:
        return bin("or");
      case vpiBitXorOp:
        return bin("xor");
      case vpiBitXnorOp:
        return bin("xnor");
      case vpiUnaryAndOp:
        return one("sv_and(" + ex(ops.at(0), width(ops[0])) + ")");
      case vpiUnaryNandOp:
        return one("(not sv_and(" + ex(ops.at(0), width(ops[0])) + "))");
      case vpiUnaryOrOp:
        return one("sv_or(" + ex(ops.at(0), width(ops[0])) + ")");
      case vpiUnaryNorOp:
        return one("(not sv_or(" + ex(ops.at(0), width(ops[0])) + "))");
      case vpiUnaryXorOp:
        return one("sv_xor(" + ex(ops.at(0), width(ops[0])) + ")");
      case vpiUnaryXNorOp:
        return one("(not sv_xor(" + ex(ops.at(0), width(ops[0])) + "))");
      case vpiNotOp:
      case vpiLogAndOp:
      case vpiLogOrOp:
      case vpiEqOp:
      case vpiNeqOp:
      case vpiCaseEqOp:
      case vpiCaseNeqOp:
      case vpiGtOp:
      case vpiGeOp:
      case vpiLtOp:
      case vpiLeOp:
        return one(bit3(e));
      case vpiLShiftOp:
      case vpiArithLShiftOp:
        return "sv_shl(" + exs(ops.at(0), w, s) + ", " +
               ex(ops.at(1), width(ops[1])) + ")";
      case vpiRShiftOp:
        return "sv_shr(" + exs(ops.at(0), w, s) + ", " +
               ex(ops.at(1), width(ops[1])) + ")";
      case vpiArithRShiftOp:
        // Of a signed result, the sign bit fills (11.4.10).
        return std::string(s ? "sv_sra(" : "sv_shr(") + exs(ops.at(0), w, s) +
               ", " + ex(ops.at(1), width(ops[1])) + ")";
      case vpiConditionOp:
        return "sv_sel(" + bit3(ops.at(0)) + ", " + exs(ops.at(1), w, s) +
               ", " + exs(ops.at(2), w, s) + ")";
      case vpiConcatOp: {
        std::string cat;
        for (const any* a : ops)
          cat += (cat.empty() ? "" : " & ") + ex(a, width(a));
        return resized("(" + cat + ")", width(e), w);
      }
      case vpiMultiConcatOp: {
        int64_t n = 0;
        const std::string x = ex(ops.at(1), width(ops[1]));
        if (constEval(ops.at(0), n) && n >= 1 && n <= 64) {
          std::string r;
          for (int64_t i = 0; i < n; i++) r += (i ? " & " : "") + x;
          return resized("(" + r + ")", width(e), w);
        }
        return resized("sv_rep(" + x + ", " + intex(ops.at(0)) + ")", width(e),
                       w);
      }
      case vpiAssignmentPatternOp:
        refuse(e, "assignment pattern whose type its context does not give");
      default:
        refuse(e, "operator " + std::to_string(o->VpiOpType()));
    }
  }

  // A select of a loop variable, a genvar or a parameter of an integer
  // value, of the VHDL integer `k`: of the bits of its 32-bit two's
  // complement value, `sv_int(k, 32)` (an `int`, an `integer`, a genvar
  // and a parameter of an unsized integer are of 32 bits, [31:0]).  A bit
  // select at an index that may leave the 32 bits reads X (sv_bitsel); a
  // part select is of constant bounds within them, which may be generics
  // (where another value leaves them, the VHDL elaboration stops).
  std::string intSel(const any* e, const std::string& k) {
    // A parameter of no type takes the type of a sized value an instance
    // gives it (IEEE 1800-2017 6.20.2): then of other bits than 32 (the
    // elaborated value is of its size).
    const parameter* pm = nullptr;
    intSelBase(e, nullptr, &pm);
    // Of 32 bits: of the type `int` or `integer` (intSelBase), or of no
    // type and an integer value.
    if (pm && untypedParam(pm)) {
      const any* v = nullptr;
      if (m_module && m_module->Param_assigns())
        for (const param_assign* pa : *m_module->Param_assigns())
          if (pa->Lhs() == pm) v = pa->Rhs();
      if (!intOnly(v))
        refuse(e,
               "select of a parameter of no type whose value is not of "
               "integers: " +
                   std::string(pm->VpiName()));
    }
    if (pm && untypedParam(pm) && m_module) {
      const auto it = m_elabByDef.find(std::string(m_module->VpiDefName()));
      if (it != m_elabByDef.end())
        for (const module_inst* m : it->second)
          if (m->Param_assigns())
            for (const param_assign* pa : *m->Param_assigns())
              if (pa->Lhs() && pa->Lhs()->VpiName() == pm->VpiName())
                if (const constant* c = any_cast<const constant*>(pa->Rhs());
                    c == nullptr || c->VpiSize() != 32)
                  refuse(e,
                         "select of a parameter of no type that an instance "
                         "sets to a sized value: " +
                             std::string(pm->VpiName()));
    }
    const std::string v = "sv_int(" + k + ", 32)";
    if (const bit_select* b = any_cast<const bit_select*>(e)) {
      const any* idx = b->VpiIndex();
      if (intOnly(idx) && !readsModuleParam(idx) && loopIndexIn(idx, 0, 31)) {
        int64_t c = 0;
        if (readsLoop(idx) || (constEval(idx, c) && c >= 0 && c <= 31))
          return "sv_u(" + v + "(" + intex(idx) + "))";
      }
      return "sv_u(sv_bitsel(std_logic_vector(" + v + "), " +
             ex(idx, width(idx)) + "))";
    }
    if (const part_select* p = any_cast<const part_select*>(e)) {
      const any* l = p->Left_range();
      const any* r = p->Right_range();
      int64_t lv = 0, rv = 0;
      if (!intOnly(l) || !intOnly(r) || readsLoop(l) || readsLoop(r) ||
          !constEval(l, lv) || !constEval(r, rv))
        refuse(e,
               "part select of an integer of bounds that are not "
               "constant");
      if (lv < rv)
        refuse(e,
               "part select of an integer against its direction "
               "([31:0])");
      if (rv < 0 || lv > 31)
        refuse(e, "part select of an integer beyond its 32 bits");
      return v + "(" + intex(l) + " downto " + intex(r) + ")";
    }
    refuse(e, "indexed part select of an integer");
  }

  // The VHDL range of a constant part select [l:r] of `o`: it runs in the
  // direction of the vector.
  std::string sliceRange(const Obj& o, const any* l, const any* r,
                         const any* at) {
    int64_t lv, rv;
    if (!constEval(l, lv) || !constEval(r, rv))
      refuse(at, "part select of bounds that are not constant");
    auto dir = m_downto.find(o.name);
    const bool down = dir == m_downto.end() || dir->second;
    if ((lv >= rv) != down && lv != rv)
      refuse(at, "part select against the direction of its vector");
    return intex(l) + (down ? " downto " : " to ") + intex(r);
  }

  // The function of the architecture that reads `o[i +: w]` or
  // `o[i -: w]` at a signal index i: the bits beyond the vector, and every
  // bit at an unknown i, are X.  Its bounds and width are literals.
  std::string ipsel(const Obj& o, const indexed_part_select* p) {
    auto b = m_bounds.find(o.name);
    int64_t w = 0;
    if (b == m_bounds.end() || !constEval(p->Width_expr(), w) || w < 1)
      refuse(p,
             "indexed part select of a vector of bounds that are not "
             "constant");
    auto dir = m_downto.find(o.name);
    const bool down = dir == m_downto.end() || dir->second;
    const bool up = p->VpiIndexedPartSelectType() != vpiNegIndexed;
    const int64_t lo = b->second.first, hi = b->second.second;
    const std::string key = o.name + (up ? " +: " : " -: ") + std::to_string(w);
    if (auto h = m_helperOf.find(key); h != m_helperOf.end()) return h->second;
    // Named like the package's functions: a SystemVerilog object of the
    // same name would make the translation fail to analyse, not differ.
    const std::string fn = "sv_part" + std::to_string(m_helperOf.size());
    m_helperOf[key] = fn;
    const std::string W = std::to_string(w);
    std::string t = "  function " + fn +
                    "(x : std_logic_vector; i : unsigned) return unsigned is\n"
                    "    variable r : unsigned(" +
                    std::to_string(w - 1) +
                    " downto 0) := (others => 'X');\n"
                    "    variable lo : integer;\n  begin\n"
                    "    if not sv_known(i) or i > " +
                    std::to_string(hi + w) +
                    " then\n      return r;\n    end if;\n"
                    "    lo := to_integer(i)" +
                    (up ? std::string() : " - " + std::to_string(w - 1)) +
                    ";\n    for k in 0 to " + std::to_string(w - 1) + " loop\n";
    // The bit k of the result: o[lo + k] of a descending vector, o[lo + w -
    // 1 - k] of an ascending one (whose left bit is the most significant).
    const std::string j =
        down ? "lo + k" : "lo + " + std::to_string(w - 1) + " - k";
    t += "      if " + j + " >= " + std::to_string(lo) + " and " + j +
         " <= " + std::to_string(hi) + " then\n        r(k) := x(" + j +
         ");\n      end if;\n    end loop;\n    return r;\n"
         "  end function;\n";
    m_helpers[fn] = t;
    return fn;
  }

  // An indexed part select whose base reads a loop parameter: within the
  // vector.
  bool ipselSafe(const Obj& o, const indexed_part_select* p) const {
    if (!readsLoop(p->Base_expr())) return true;
    int64_t wd = 0;
    if (!constEval(p->Width_expr(), wd) || wd < 1) return false;
    const bool pos = p->VpiIndexedPartSelectType() != vpiNegIndexed;
    return pos ? loopSafe(o, p->Base_expr(), 0, wd - 1)
               : loopSafe(o, p->Base_expr(), wd - 1, 0);
  }

  std::string indexedRange(const indexed_part_select* p) {
    const Obj& o = refObj(p);
    if (!intOnly(p->Width_expr()))
      refuse(p, "indexed part select of a width that is not constant");
    auto dir = m_downto.find(o.name);
    const bool down = dir == m_downto.end() || dir->second;
    const std::string base =
        intOnly(p->Base_expr())
            ? intex(p->Base_expr())
            : "to_integer(" + ex(p->Base_expr(), width(p->Base_expr())) + ")";
    const std::string wd = intex(p->Width_expr());
    const bool pos = p->VpiIndexedPartSelectType() != vpiNegIndexed;
    // [b +: w] holds b .. b+w-1; [b -: w] holds b-w+1 .. b.
    const std::string lo = pos ? base : "(" + base + " - " + wd + " + 1)";
    const std::string hi = pos ? "(" + base + " + " + wd + " - 1)" : base;
    return down ? hi + " downto " + lo : lo + " to " + hi;
  }

  // --------------------------------------------------------- statements

  // The target of an assignment: its VHDL text, and its width.
  struct Target {
    std::string text;
    std::string width;
    bool bit = false;
    std::string guard;  // a dynamic index: in range
    // Of a packed array at a signal index: the loops over its indices
    // (`k in 0 to 3`) the assignment is in; the guard picks the index.
    std::vector<std::string> loops;
    // Its packed type, of a whole object, a member or an element: an
    // assignment pattern takes it (IEEE 1800-2017 10.9).
    const typespec* ts = nullptr;
  };

  Target target(const any* lhs, bool inProcess) {
    Target t;
    // A declaration's initializer in a function body: the object itself.
    if (m_fnCur && lhs)
      if (const Obj* o = objOf(lhs); o && m_fnNames.count(o->name)) {
        t.text = o->name;
        t.width = o->sh.width;
        t.bit = o->sh.k == Shape::Bit;
        t.ts = o->ts;
        return t;
      }
    if (PSel ps; psel(lhs, ps)) {
      // At a signal index, the assignment is in a loop over the indices of
      // its dimension, guarded by the index: none is written at an unknown
      // index or one beyond the dimension, as in SystemVerilog.
      if (!ps.sig.empty() && !inProcess)
        refuse(lhs,
               "continuous assignment to a select of a packed array at a "
               "signal index");
      for (size_t j = 0; j < ps.sig.size(); j++) {
        const PDim& d = ps.o->dims[ps.sigDim[j]];
        const std::string k = "sv_loop" + std::to_string(++m_loopCount);
        t.loops.push_back(k + " in " + (d.down() ? d.r : d.l) + " to " +
                          (d.down() ? d.l : d.r));
        const std::string i = ex(ps.sig[j], width(ps.sig[j]));
        if (!t.guard.empty()) t.guard += " and ";
        t.guard.append("sv_known(").append(i).append(") and ");
        t.guard.append(i).append(" = ").append(k);
        addPos(ps.lo, d, false, 0, k,
               elemBits(ps.o->dims, static_cast<int>(ps.sigDim[j])));
      }
      const std::string n = inProcess ? nameOf(*ps.o) : ps.o->name;
      t.text = n + "(" +
               (ps.bit ? ps.lo.text() : ps.hi() + " downto " + ps.lo.text()) +
               ")";
      t.width = ps.bit ? "1" : ps.w;
      t.bit = ps.bit;
      return t;
    }
    switch (lhs ? lhs->UhdmType() : 0) {
      case uhdmhier_path: {
        xmrObj(lhs, true);
        if (const Obj* g = genRefObj(lhs)) {
          if (inProcess)
            refuse(lhs,
                   "assignment in a process to a net of a generate "
                   "block by its path: " +
                       std::string(lhs->VpiName()));
          t.text = g->name;
          t.width = g->sh.width;
          t.bit = g->sh.k == Shape::Bit;
          return t;
        }
        const Member m = member(lhs);
        if (m.idx && !inProcess && !intOnly(m.idx))
          refuse(lhs, "continuous assignment to an element of a signal index");
        t.text =
            memberText(m, inProcess ? nameOf(*m.base) : m.base->name, &t.guard);
        t.width = memberWidth(m);
        t.bit = m.bit;
        t.ts = m.ts;
        return t;
      }
      case uhdmref_obj: {
        const Obj& o = refObj(lhs);
        if (o.isArray) refuse(lhs, "assignment to a whole array");
        t.text = inProcess ? nameOf(o) : o.name;
        t.width = o.sh.width;
        t.bit = o.sh.k == Shape::Bit;
        t.ts = o.ts;
        return t;
      }
      case uhdmbit_select: {
        const bit_select* b = any_cast<const bit_select*>(lhs);
        const Obj& o = refObj(lhs);
        const std::string n = inProcess ? nameOf(o) : o.name;
        if (o.isArray) {
          if (!inProcess && !intOnly(b->VpiIndex()))
            refuse(lhs,
                   "continuous assignment to an element of a signal index");
          t.text = element(o, n, b->VpiIndex(), lhs, &t.guard);
          t.width = elemWidth(o);
          t.bit = o.sh.k == Shape::Bit;
          t.ts = o.elemTs;
          return t;
        }
        if (o.sh.k != Shape::Vec) refuse(lhs, "bit select of a scalar");
        if (intOnly(b->VpiIndex()) && loopSafe(o, b->VpiIndex())) {
          t.text = n + "(" + intex(b->VpiIndex()) + ")";
        } else {
          if (!inProcess)
            refuse(lhs, "continuous assignment to a bit of a signal index");
          const std::string i =
              "to_integer(" + ex(b->VpiIndex(), width(b->VpiIndex())) + ")";
          t.text = n + "(" + i + ")";
          t.guard = "sv_in(" + n + ", " +
                    ex(b->VpiIndex(), width(b->VpiIndex())) + ")";
        }
        t.width = "1";
        t.bit = true;
        return t;
      }
      case uhdmpart_select: {
        const part_select* p = any_cast<const part_select*>(lhs);
        const Obj& o = refObj(lhs);
        if (o.isArray) refuse(lhs, "assignment to a slice of an array");
        t.text = (inProcess ? nameOf(o) : o.name) + "(" +
                 sliceRange(o, p->Left_range(), p->Right_range(), lhs) + ")";
        t.width = width(lhs);
        return t;
      }
      case uhdmindexed_part_select: {
        const indexed_part_select* p =
            any_cast<const indexed_part_select*>(lhs);
        if (!intOnly(p->Base_expr()))
          refuse(lhs, "assignment to a part select of a signal base");
        const Obj& o = refObj(lhs);
        if (o.isArray) refuse(lhs, "assignment to a slice of an array");
        if (!ipselSafe(o, p))
          refuse(lhs,
                 "assignment to a part select of a loop that may leave "
                 "the vector");
        t.text = (inProcess ? nameOf(o) : o.name) + "(" + indexedRange(p) + ")";
        t.width = width(lhs);
        return t;
      }
      default:
        refuse(lhs,
               "assignment target that is not a signal, a bit or a "
               "part of one");
    }
  }

  // An expression assigned to `w` bits: computed at the width of its
  // context, the wider of the target and itself, then cut to the target.
  std::string exTo(const any* e, const std::string& w) {
    const std::string own = width(e);
    if (own == w) return ex(e, w);
    const std::string ctx = maxw(w, own);
    return resized(ex(e, ctx), ctx, w);
  }

  // ------------------------------------------------ assignment patterns

  static const operation* patternOp(const any* e) {
    const operation* o = any_cast<const operation*>(e);
    return o && o->VpiOpType() == vpiAssignmentPatternOp ? o : nullptr;
  }

  // Whether an expression is an assignment pattern or a conditional of
  // one in a branch.
  static bool hasPattern(const any* e) {
    if (patternOp(e)) return true;
    const operation* o = any_cast<const operation*>(e);
    if (o == nullptr || o->VpiOpType() != vpiConditionOp || !o->Operands())
      return false;
    return std::any_of(o->Operands()->begin(), o->Operands()->end(),
                       [](const any* a) { return hasPattern(a); });
  }

  // The elements of an assignment pattern: in order, or by member name
  // or index (`'{b: x}`, `'{3: x}`) and a default.
  struct PatElems {
    std::vector<const any*> pos;
    std::map<std::string, const any*, std::less<>> key;
    const any* dflt = nullptr;
    bool keyed = false;
  };

  PatElems patElems(const operation* o, bool byIndex) {
    PatElems p;
    if (o->Operands() == nullptr) refuse(o, "assignment pattern of no element");
    for (const any* x : *o->Operands()) {
      const tagged_pattern* t = any_cast<const tagged_pattern*>(x);
      if ((t != nullptr) != p.keyed && (!p.pos.empty() || p.keyed))
        refuse(o, "assignment pattern of elements in order and by key");
      if (t == nullptr) {
        p.pos.push_back(x);
        continue;
      }
      p.keyed = true;
      const typespec* k = actualTs(t->Typespec());
      std::string name;
      if (any_cast<const string_typespec*>(k)) {
        name = k->VpiName();
        if (name == "default") {
          if (p.dflt) refuse(o, "assignment pattern of two defaults");
          p.dflt = t->Pattern();
          continue;
        }
        if (byIndex)
          refuse(t, "assignment pattern of a packed array keyed by a name: " +
                        name);
      } else {
        // An index: a decimal literal; a type key (`int: 0`) and an
        // index of another expression are refused.
        name = t->VpiName();
        if (!byIndex || any_cast<const integer_typespec*>(k) == nullptr ||
            name.empty() || !std::all_of(name.begin(), name.end(), ::isdigit) ||
            name.size() > 9)
          refuse(t, byIndex ? "assignment pattern of an index key that is "
                              "not a decimal literal"
                            : "assignment pattern of a key that is not a "
                              "member name");
        name = std::to_string(std::stoll(name));
      }
      if (!p.key.emplace(name, t->Pattern()).second)
        refuse(t, "assignment pattern of a key given twice: " + name);
    }
    return p;
  }

  // Whether a value has the same bits at any width: 0, '0, '1.  Of a
  // default of a pattern, a member of a structure type is then the same
  // set as a whole or member by member.
  bool sameAtAnyWidth(const any* v) const {
    const constant* k = any_cast<const constant*>(v);
    if (k == nullptr) return false;
    if (char c; fill(k, c)) return c == '0' || c == '1';
    int64_t n = 0;
    std::string bits;
    return constEval(v, n) && n == 0 && constBits(k, constSize(k), bits) &&
           bits.find_first_not_of('0') == std::string::npos;
  }

  // The value of a member or element of the type `ts` from its packed
  // dimension `dim` (of a structure, 0), `w` bits, of a pattern: a
  // pattern of that type, else assigned to it.  A default sets a vector
  // of one dimension or a bit as a whole, and each element of an array
  // of more (IEEE 1800-2017 10.9.1, 10.9.2); of a member of a structure
  // or a packed array type, the tools differ (Verilator sets it as a
  // whole), refused but of a value of the same bits both ways.
  std::string patElem(const any* v, const typespec* ts, size_t dim, int64_t w,
                      bool fromDefault, bool member) {
    if (const operation* p = patternOp(v)) return pattern(p, ts, dim);
    if (hasPattern(v)) refuse(v, "assignment pattern in a conditional element");
    if (!fromDefault) return exTo(v, std::to_string(w));
    std::vector<const range*> rs;
    const bool vec = packedRanges(ts, rs);
    if (vec && rs.size() <= dim + 1) return exTo(v, std::to_string(w));
    if (!member && vec) {
      // Of an array of more dimensions: each element.
      int64_t l = 0, r = 0;
      if (!constEval(rs[dim]->Left_expr(), l) ||
          !constEval(rs[dim]->Right_expr(), r))
        refuse(v,
               "assignment pattern of a type of bounds that are not constant");
      const int64_t n = (l > r ? l - r : r - l) + 1;
      const std::string x = patElem(v, ts, dim + 1, w / n, true, false);
      return n == 1 ? x : "sv_rep(" + x + ", " + std::to_string(n) + ")";
    }
    if (!sameAtAnyWidth(v))
      refuse(v,
             "default of an assignment pattern for a member of a structure "
             "or a packed array type, of a value other than 0, '0 or '1");
    return exTo(v, std::to_string(w));
  }

  // An assignment pattern of the packed type `ts` (IEEE 1800-2017 10.9),
  // which its context gives it, from its dimension `dim` of a packed
  // array: its bits, unsigned, of its type's width.  A structure's first
  // member and an array's element at the left bound are the highest.
  std::string pattern(const operation* o, const typespec* ts, size_t dim = 0) {
    if (ts == nullptr) refuse(o, "assignment pattern of a scalar");
    if (any_cast<const union_typespec*>(ts))
      refuse(o, "assignment pattern of a union");
    if (any_cast<const enum_typespec*>(ts))
      refuse(o, "assignment pattern of an enumeration");
    packedWidth(ts, o);
    std::vector<std::string> parts;
    if (const struct_typespec* st = any_cast<const struct_typespec*>(ts)) {
      if (dim != 0)
        refuse(o, "assignment pattern of a packed array of structures");
      if (st->Members() == nullptr)
        refuse(o, "assignment pattern of a structure of no member");
      const VectorOftypespec_member& ms = *st->Members();
      const PatElems pe = patElems(o, false);
      if (!pe.keyed && pe.pos.size() != ms.size())
        refuse(o,
               "assignment pattern of a number of elements other than its "
               "type's");
      for (const auto& kv : pe.key) {
        bool has = false;
        for (const typespec_member* m : ms)
          has = has || m->VpiName() == kv.first;
        if (!has)
          refuse(o, "assignment pattern of a member the type does not have: " +
                        kv.first);
      }
      for (size_t i = 0; i < ms.size(); i++) {
        const typespec* mt = actualTs(ms[i]->Typespec());
        const any* v = pe.keyed ? nullptr : pe.pos[i];
        bool fromDefault = false;
        if (pe.keyed) {
          if (auto it = pe.key.find(ms[i]->VpiName()); it != pe.key.end())
            v = it->second;
          else
            v = pe.dflt, fromDefault = true;
        }
        if (v == nullptr)
          refuse(o, "assignment pattern that gives no value to a member: " +
                        std::string(ms[i]->VpiName()));
        parts.push_back(
            patElem(v, mt, 0, packedWidth(mt, o), fromDefault, true));
      }
    } else {
      std::vector<const range*> rs;
      if (!packedRanges(ts, rs) || rs.empty())
        refuse(o,
               "assignment pattern of a type that is not a structure or a "
               "packed array of bits");
      if (dim >= rs.size()) refuse(o, "assignment pattern of a bit");
      std::vector<int64_t> ls, rv;
      for (const range* rg : rs) {
        int64_t l = 0, r = 0;
        if (!constEval(rg->Left_expr(), l) || !constEval(rg->Right_expr(), r))
          refuse(
              o,
              "assignment pattern of a type of bounds that are not constant");
        ls.push_back(l);
        rv.push_back(r);
      }
      const int64_t l = ls[dim], r = rv[dim];
      const int64_t n = (l > r ? l - r : r - l) + 1;
      int64_t ew = 1;
      for (size_t j = dim + 1; j < rs.size(); j++)
        ew *= (ls[j] > rv[j] ? ls[j] - rv[j] : rv[j] - ls[j]) + 1;
      const PatElems pe = patElems(o, true);
      if (!pe.keyed && static_cast<int64_t>(pe.pos.size()) != n)
        refuse(o,
               "assignment pattern of a number of elements other than its "
               "type's");
      for (const auto& kv : pe.key)
        if (const int64_t k = std::stoll(kv.first);
            k < std::min(l, r) || k > std::max(l, r))
          refuse(o, "assignment pattern of an index the type does not have: " +
                        kv.first);
      for (int64_t i = 0; i < n; i++) {
        const any* v = pe.keyed ? nullptr : pe.pos[i];
        bool fromDefault = false;
        if (pe.keyed) {
          const int64_t k = l > r ? l - i : l + i;
          if (auto it = pe.key.find(std::to_string(k)); it != pe.key.end())
            v = it->second;
          else
            v = pe.dflt, fromDefault = true;
          if (v == nullptr)
            refuse(o, "assignment pattern that gives no value to an element: " +
                          std::to_string(k));
        }
        parts.push_back(patElem(v, ts, dim + 1, ew, fromDefault, false));
      }
    }
    // A run of the same element: one replication.
    std::vector<std::string> runs;
    for (size_t i = 0; i < parts.size();) {
      size_t j = i;
      while (j < parts.size() && parts[j] == parts[i]) j++;
      runs.push_back(j - i == 1 ? parts[i]
                                : "sv_rep(" + parts[i] + ", " +
                                      std::to_string(j - i) + ")");
      i = j;
    }
    std::string cat;
    for (const std::string& x : runs) cat += (cat.empty() ? "" : " & ") + x;
    return runs.size() == 1 ? cat : "(" + cat + ")";
  }

  // An expression of the packed type `ts`, of `w` bits: an assignment
  // pattern, or a conditional of one in a branch, takes the type; a
  // branch of another value is of the context's width, unsigned, as the
  // pattern (IEEE 1800-2017 11.4.11, 11.8.2).
  std::string typedEx(const any* e, const typespec* ts, const std::string& w) {
    if (const operation* p = patternOp(e)) return pattern(p, ts);
    const operation* o = any_cast<const operation*>(e);
    std::vector<const any*> ops(o->Operands()->begin(), o->Operands()->end());
    std::string ctx = w;
    for (size_t i = 1; i < 3; i++) {
      if (patternOp(ops.at(i))) continue;
      if (hasPattern(ops[i]))
        refuse(e, "assignment pattern in a conditional of a conditional");
      ctx = maxw(ctx, width(ops[i]));
    }
    auto br = [&](const any* b) {
      if (const operation* p = patternOp(b))
        return resized(pattern(p, ts), w, ctx);
      return exs(b, ctx, false);
    };
    return resized(
        "sv_sel(" + bit3(ops[0]) + ", " + br(ops[1]) + ", " + br(ops[2]) + ")",
        ctx, w);
  }

  std::string value(const Target& t, const any* rhs) {
    if (hasPattern(rhs)) {
      if (t.ts == nullptr)
        refuse(rhs, "assignment pattern to a target of a type not known");
      // Of a type of constant bounds (packedWidth): the target's width,
      // which may be its attribute (`d'length`).
      const std::string w = std::to_string(packedWidth(t.ts, rhs));
      if (std::all_of(t.width.begin(), t.width.end(), ::isdigit) &&
          t.width != w)
        refuse(rhs,
               "assignment pattern of a type of another width than its "
               "target");
      const std::string v = typedEx(rhs, t.ts, w);
      return t.bit ? "sv_bit(" + v + ")" : "std_logic_vector(" + v + ")";
    }
    if (t.bit) return "sv_bit(" + exTo(rhs, "1") + ")";
    return "std_logic_vector(" + exTo(rhs, t.width) + ")";
  }

  // The object an assignment target writes.
  const any* writtenObj(const any* lhs) {
    if (const any* k = ifcRef(lhs)) return k;
    // A member writes its structure.
    if (const hier_path* hp = any_cast<const hier_path*>(lhs))
      if (hp->Path_elems() && !hp->Path_elems()->empty())
        return writtenObj(hp->Path_elems()->front());
    const any* a = nullptr;
    if (const ref_obj* r = any_cast<const ref_obj*>(lhs)) a = r->Actual_group();
    if (const bit_select* b = any_cast<const bit_select*>(lhs))
      a = b->Actual_group();
    if (const part_select* p = any_cast<const part_select*>(lhs))
      a = p->Actual_group();
    if (const indexed_part_select* p =
            any_cast<const indexed_part_select*>(lhs))
      a = p->Actual_group();
    if (a && objOf(a) == nullptr)
      if (const auto it = m_netOfName.find(lower(a->VpiName()));
          it != m_netOfName.end())
        a = it->second;
    if (a == nullptr && lhs != nullptr)
      if (auto it = m_keyByName.find(std::string(lhs->VpiName()));
          it != m_keyByName.end())
        a = it->second;
    return a;
  }

  void written(const any* s, std::set<const any*>& w) {
    if (s == nullptr) return;
    switch (s->UhdmType()) {
      case uhdmassignment:
        if (const any* a = writtenObj(any_cast<const assignment*>(s)->Lhs()))
          w.insert(a);
        return;
      case uhdmbegin:
        if (const auto* v = any_cast<const begin*>(s)->Stmts())
          for (const any* x : *v) written(x, w);
        return;
      case uhdmnamed_begin:
        if (const auto* v = any_cast<const named_begin*>(s)->Stmts())
          for (const any* x : *v) written(x, w);
        return;
      case uhdmif_stmt:
        written(any_cast<const if_stmt*>(s)->VpiStmt(), w);
        return;
      case uhdmif_else:
        written(any_cast<const if_else*>(s)->VpiStmt(), w);
        written(any_cast<const if_else*>(s)->VpiElseStmt(), w);
        return;
      case uhdmcase_stmt:
        if (const auto* v = any_cast<const case_stmt*>(s)->Case_items())
          for (const case_item* ci : *v) written(ci->Stmt(), w);
        return;
      case uhdmfor_stmt:
        written(any_cast<const for_stmt*>(s)->VpiStmt(), w);
        return;
      case uhdmfunc_call:
      case uhdmtask_call: {
        const tf_call* tc = any_cast<const tf_call*>(s);
        const auto it = m_fns.find(
            s->UhdmType() == uhdmtask_call
                ? static_cast<const any*>(any_cast<const task_call*>(s)->Task())
                : any_cast<const func_call*>(s)->Function());
        if (it == m_fns.end() || tc->Tf_call_args() == nullptr) return;
        for (size_t i = 0;
             i < tc->Tf_call_args()->size() && i < it->second.outs.size(); i++)
          if (it->second.outs[i])
            if (const any* a = writtenObj(tc->Tf_call_args()->at(i)))
              w.insert(a);
        return;
      }
      default:
        return;
    }
  }

  // The VHDL names of the objects an expression reads.
  void reads(const any* e, std::set<std::string>& r) {
    if (e == nullptr) return;
    switch (e->UhdmType()) {
      case uhdmhier_path:
        if (const Obj* g = genRefObj(e)) {
          r.insert(g->name.substr(0, g->name.find('(')));
          return;
        }
        if (const Obj* g = xmrObj(e, false)) {
          r.insert(g->name);
          return;
        }
        if (const any* k = ifcRef(e)) {
          r.insert(m_objs.at(k).name);
          return;
        }
        if (const hier_path* hp = any_cast<const hier_path*>(e))
          if (hp->Path_elems() && !hp->Path_elems()->empty())
            reads(hp->Path_elems()->front(), r);
        return;
      case uhdmref_obj:
      case uhdmbit_select:
      case uhdmpart_select:
      case uhdmindexed_part_select:
      case uhdmvar_select:
        if (enumOf(e)) return;
        if (const ref_obj* ro = any_cast<const ref_obj*>(e);
            ro && e->UhdmType() == uhdmref_obj &&
            m_loopOnly.count(ro->Actual_group()))
          return;
        if (!paramOf(e)) {
          try {
            r.insert(refObj(e).name);
          } catch (const Refusal&) {
          }
        }
        if (const bit_select* b = any_cast<const bit_select*>(e))
          reads(b->VpiIndex(), r);
        if (const indexed_part_select* p =
                any_cast<const indexed_part_select*>(e))
          reads(p->Base_expr(), r);
        if (const var_select* v = any_cast<const var_select*>(e))
          if (v->Exprs())
            for (const any* x : *v->Exprs()) {
              if (!sliceOf(x, e))
                reads(x, r);
              else if (const indexed_part_select* p =
                           any_cast<const indexed_part_select*>(x))
                reads(p->Base_expr(), r);
            }
        return;
      default:
        break;
    }
    if (const operation* o = any_cast<const operation*>(e))
      if (o->Operands())
        for (const any* a : *o->Operands()) reads(unTag(a), r);
    if (const any* a = castArg(e)) reads(a, r);
    if (const func_call* fc = any_cast<const func_call*>(e))
      if (fc->Tf_call_args())
        for (const any* a : *fc->Tf_call_args()) reads(a, r);
  }

  static std::string ind(int d) { return std::string(2 * d, ' '); }

  // The width of a selector whose type has a constant range, or -1.
  int64_t constWidth(const any* e) {
    if (e == nullptr || e->UhdmType() != uhdmref_obj) return -1;
    const Obj* o = nullptr;
    try {
      o = &refObj(e);
    } catch (const Refusal&) {
      return -1;
    }
    auto it = m_types.find(o->name);
    if (it == m_types.end()) return -1;
    if (it->second == "std_logic") return 1;
    static const std::regex re(R"(\((\d+) (downto|to) (\d+)\)$)");
    std::smatch mt;
    if (!std::regex_search(it->second, mt, re)) return -1;
    const int64_t l = std::stoll(mt[1]), r = std::stoll(mt[3]);
    return (l > r ? l - r : r - l) + 1;
  }

  // Whether the constant items of a case cover every 2-state value of its
  // selector, which is at most 16 bits wide.
  bool coversAll(const case_stmt* c) {
    const int64_t w = constWidth(c->VpiCondition());
    if (w < 1 || w > 16 || c->Case_items() == nullptr) return false;
    std::set<int64_t> seen;
    for (const case_item* ci : *c->Case_items())
      for (const any* x : *ci->VpiExprs()) {
        int64_t v = 0;
        if (!constEval(x, v)) return false;
        if (v >= 0 && v < (int64_t{1} << w)) seen.insert(v);
      }
    return static_cast<int64_t>(seen.size()) == (int64_t{1} << w);
  }

  // The characters of a string literal (IEEE 1800-2023 5.9.1): \n, \t,
  // \\, \", \v, \f, \a, an octal code of 1 to 3 digits, \x of 1 or 2
  // hex digits, and a \ at the end of a line, which continues it.  Another
  // escape is refused.
  std::string stringText(const any* at) {
    std::string_view v = any_cast<const constant*>(at)->VpiValue();
    v.remove_prefix(std::string_view("STRING:").size());
    std::string t;
    for (size_t i = 0; i < v.size(); ++i) {
      if (v[i] != '\\') {
        t += v[i];
        continue;
      }
      if (++i == v.size()) refuse(at, "string literal that ends in an escape");
      const char c = v[i];
      switch (c) {
        case 'n':
          t += '\n';
          break;
        case 't':
          t += '\t';
          break;
        case 'v':
          t += '\v';
          break;
        case 'f':
          t += '\f';
          break;
        case 'a':
          t += '\a';
          break;
        case '\\':
        case '"':
          t += c;
          break;
        case '\r':
          // \ and a new line continue the string on the next line (5.9).
          if (i + 1 < v.size() && v[i + 1] == '\n') ++i;
          break;
        case '\n':
          break;
        case 'x': {
          int n = 0;
          int k = 0;
          while (k < 2 && i + 1 < v.size() &&
                 std::isxdigit(static_cast<unsigned char>(v[i + 1]))) {
            const char h = static_cast<char>(
                std::tolower(static_cast<unsigned char>(v[++i])));
            n = n * 16 + (h <= '9' ? h - '0' : h - 'a' + 10);
            ++k;
          }
          if (k == 0)
            refuse(at, "string literal with an escape \\x of no digit");
          t += static_cast<char>(n);
          break;
        }
        default: {
          if (c < '0' || c > '7')
            refuse(at, std::string("string literal with the escape \\") + c);
          int n = c - '0';
          for (int k = 1;
               k < 3 && i + 1 < v.size() && v[i + 1] >= '0' && v[i + 1] <= '7';
               ++k)
            n = n * 8 + (v[++i] - '0');
          t += static_cast<char>(n & 0xFF);
        }
      }
    }
    return t;
  }

  // A text as a VHDL string expression: its printable characters in
  // string literals, the others character'val(n).
  static std::string vhdlText(const std::string& t) {
    std::vector<std::string> pieces;
    std::string run;
    for (const char c : t) {
      const auto u = static_cast<unsigned char>(c);
      if (u >= 0x20 && u <= 0x7e) {
        run += c;
        if (c == '"') run += '"';
        continue;
      }
      if (!run.empty()) pieces.push_back("\"" + run + "\"");
      run.clear();
      pieces.push_back("character'val(" + std::to_string(u) + ")");
    }
    if (!run.empty() || pieces.empty()) pieces.push_back("\"" + run + "\"");
    // The first a string, of which the others are characters or strings.
    std::string r = pieces.front().front() == '"'
                        ? "string'(" + pieces.front() + ")"
                        : "string'(\"\") & " + pieces.front();
    for (size_t k = 1; k < pieces.size(); ++k) r += " & " + pieces[k];
    return r;
  }

  // An empty argument of a task call, `$display(a,,b)`: the folded model
  // has an integer 0 of no parent and no width in the source.
  static bool emptyArg(const any* a) {
    const constant* k = any_cast<const constant*>(a);
    return k != nullptr && k->VpiParent() == nullptr &&
           k->VpiValue() == "INT:0" && k->VpiLineNo() == k->VpiEndLineNo() &&
           k->VpiColumnNo() == k->VpiEndColumnNo();
  }

  // The value of an argument of a display task, a VHDL string: `spec` of
  // d, h, o, b, c; `w` its field width, -1 of none given.
  std::string displayValue(const any* a, char spec, int w) {
    if (isString(a))
      refuse(a, std::string("string literal displayed by %") + spec);
    if (const sys_func_call* f = any_cast<const sys_func_call*>(a))
      refuse(a, "display of the system function " + std::string(f->VpiName()));
    const std::string v = ex(a, width(a));
    const std::string ws = std::to_string(w);
    switch (spec) {
      case 'd':
        return "sv_fmt_d(" + v + ", " + (sgn(a) ? "true" : "false") + ", " +
               ws + ")";
      case 'h':
        return "sv_fmt_r(" + v + ", 4, " + ws + ")";
      case 'o':
        return "sv_fmt_r(" + v + ", 3, " + ws + ")";
      case 'b':
        return "sv_fmt_r(" + v + ", 1, " + ws + ")";
      default:
        return "sv_fmt_c(" + v + ")";
    }
  }

  // What a display or severity task prints of its arguments, a VHDL
  // string expression (IEEE 1800-2023 21.2.1): a string literal is a
  // format, its specifiers each taking the next argument; another argument
  // is its value in the task's radix `radix` (d, h, o, b).  Refused: the
  // specifiers of time (%t), of reals (%f, %e, %g), of hierarchy (%m, %l)
  // and the others the translation does not write, a field width but of
  // %d (or 0), and a value that is not a literal for %s.
  std::string displayText(const any* call, const std::vector<const any*>& args,
                          char radix) {
    std::string r;
    std::string lit;
    const auto flush = [&]() {
      if (lit.empty()) return;
      r += (r.empty() ? "" : " & ") + vhdlText(lit);
      lit.clear();
    };
    const auto add = [&](const std::string& x) {
      flush();
      r += (r.empty() ? "" : " & ") + x;
    };
    for (size_t i = 0; i < args.size();) {
      const any* a = args[i++];
      // An empty argument prints a space (IEEE 1800-2023 21.2.1.1).
      if (a == nullptr || emptyArg(a)) {
        lit += ' ';
        continue;
      }
      if (!isString(a)) {
        add(displayValue(a, radix, -1));
        continue;
      }
      const std::string f = stringText(a);
      for (size_t k = 0; k < f.size(); ++k) {
        if (f[k] != '%') {
          lit += f[k];
          continue;
        }
        size_t j = k + 1;
        int w = -1;
        while (j < f.size() && f[j] >= '0' && f[j] <= '9') {
          w = (w < 0 ? 0 : w * 10) + (f[j] - '0');
          ++j;
        }
        if (j == f.size()) refuse(a, "format that ends in %");
        const char c =
            static_cast<char>(std::tolower(static_cast<unsigned char>(f[j])));
        k = j;
        if (c == '%') {
          lit += '%';
          continue;
        }
        if (c == 't') refuse(a, "format specifier %t (time)");
        if (c == 'f' || c == 'e' || c == 'g' || f[j] == '.')
          refuse(a, "format specifier of a real value (%f, %e, %g)");
        if (c == 'm' || c == 'l')
          refuse(a, std::string("format specifier %") + c +
                        " (the hierarchical name of the scope)");
        char spec = c;
        if (c == 'x') spec = 'h';
        if (spec != 'd' && spec != 'h' && spec != 'o' && spec != 'b' &&
            spec != 'c' && spec != 's')
          refuse(a, std::string("format specifier %") + f[j]);
        if (w > 0 && spec != 'd')
          refuse(a, std::string("format field width of %") + f[j]);
        if (i == args.size() || args[i] == nullptr || emptyArg(args[i]))
          refuse(a,
                 std::string("format specifier %") + f[j] + " of no argument");
        const any* v = args[i++];
        if (spec == 's') {
          if (!isString(v))
            refuse(v, "%s of a value that is not a string literal");
          lit += stringText(v);
          continue;
        }
        add(displayValue(v, spec, w));
      }
    }
    flush();
    return r.empty() ? "string'(\"\")" : r;
  }

  // A system task as a statement: $display, $write (and their b, o, h
  // forms) write their text to `std.textio.output`; $info, $warning,
  // $error, $fatal are reports of severity note, warning, error, failure
  // (IEEE 1800-2023 20.10), their text a format.  Refused: in a function or
  // a task; in a combinational process (a VHDL process also runs at time
  // 0 and on each delta cycle, printing where the SV one does not);
  // $monitor and $strobe, which print at the end of a time step; the
  // other system tasks.
  void sysTask(const sys_func_call* f, int d, std::string& out) {
    const std::string n(f->VpiName());
    static const std::map<std::string, std::pair<char, bool>> display = {
        {"$display", {'d', true}},  {"$displayb", {'b', true}},
        {"$displayo", {'o', true}}, {"$displayh", {'h', true}},
        {"$write", {'d', false}},   {"$writeb", {'b', false}},
        {"$writeo", {'o', false}},  {"$writeh", {'h', false}}};
    static const std::map<std::string, std::string> severity = {
        {"$info", "note"},
        {"$warning", "warning"},
        {"$error", "error"},
        {"$fatal", "failure"}};
    const auto di = display.find(n);
    const auto si = severity.find(n);
    if (di == display.end() && si == severity.end()) {
      if (n.rfind("$monitor", 0) == 0 || n.rfind("$strobe", 0) == 0)
        refuse(f,
               "system task " + n + " (it prints at the end of a time step)");
      refuse(f, "system task " + n);
    }
    if (m_fnCur != nullptr)
      refuse(f, "system task " + n + " in a function or a task");
    if (m_combAssert)
      refuse(f, "system task " + n + " in a combinational process");
    std::vector<const any*> args;
    if (f->Tf_call_args())
      for (const any* x : *f->Tf_call_args()) args.push_back(x);
    if (di != display.end()) {
      std::string t = displayText(f, args, di->second.first);
      if (di->second.second)
        t += " & LF";
      else if (t == "string'(\"\")") {
        out += ind(d) + "null;\n";
        return;
      }
      out += ind(d) + "std.textio.write(std.textio.output, " + t + ");\n";
      return;
    }
    // $fatal's first argument, the finish number, is not printed.
    if (n == "$fatal" && !args.empty() && !isString(args.front()))
      args.erase(args.begin());
    out += ind(d) + "report " + displayText(f, args, 'd') + " severity " +
           si->second + ";\n";
  }

  // `blocking`: the process is combinational (its assignments blocking);
  // otherwise clocked (non-blocking).
  // An immediate assertion: `assert C;` and `assert C else $error(...)`
  // become the sequential `assert C report "..." severity ...;`, the
  // failure's severity from its system task ($info: note, $warning,
  // $error -- the default --, $fatal: failure) and its message kept.  An
  // X or Z condition fails, in both.  In a clocked process it stays in
  // place.  In a combinational process it would report the values of the
  // delta cycles too (the inputs before the logic settles, an output's
  // initial value at time 0): it goes to a postponed process, run once in
  // a time step, on its last delta cycle, which is what a deferred
  // assertion (`assert #0`, `assert final`, 16.4) reports, and so they go
  // there too.  Refused: a pass action, a failure action that is not one
  // of those tasks, a message of format arguments, specifiers or escapes
  // (but \" and \\); in a combinational process, a condition (its own or
  // of an if or a case around it) that reads what is not a signal, or an
  // assertion in a loop; one in a function.  The label is dropped; a comment
  // gives the source line (which the cosimulation of the harness reads).
  std::string immediateAssert(const immediate_assert* a) {
    if (m_fnCur != nullptr)
      refuse(a, "immediate assertion in a function or a task");
    if (a->Stmt() != nullptr) refuse(a, "assertion with a pass action");
    std::string sev = "error";
    std::string msg;
    const any* e = a->Else_stmt();
    while (e != nullptr && e->UhdmType() == uhdmbegin) {
      const auto* v = any_cast<const begin*>(e)->Stmts();
      if (v == nullptr || v->empty())
        refuse(e, "assertion with an empty failure action");
      if (v->size() != 1)
        refuse(e, "assertion failure action of more than one statement");
      e = v->front();
    }
    if (e != nullptr) {
      const sys_func_call* f = any_cast<const sys_func_call*>(e);
      const std::string_view n = f ? f->VpiName() : std::string_view();
      if (n == "$info")
        sev = "note";
      else if (n == "$warning")
        sev = "warning";
      else if (n == "$error")
        sev = "error";
      else if (n == "$fatal")
        sev = "failure";
      else
        refuse(e,
               "assertion failure action that is not $info, $warning, "
               "$error or $fatal" +
                   (n.empty() ? std::string() : ": " + std::string(n)));
      std::vector<const any*> args;
      if (f->Tf_call_args())
        for (const any* x : *f->Tf_call_args()) args.push_back(x);
      // $fatal's first argument, the finish number, is not reported.
      if (n == "$fatal" && !args.empty() && !isString(args.front()))
        args.erase(args.begin());
      if (args.size() > 1) refuse(e, "assertion message with format arguments");
      if (!args.empty()) {
        if (!isString(args.front()))
          refuse(args.front(), "assertion message that is not a string");
        std::string_view v =
            any_cast<const constant*>(args.front())->VpiValue();
        v.remove_prefix(std::string_view("STRING:").size());
        for (size_t i = 0; i < v.size(); ++i) {
          const char c = v[i];
          if (c == '%') {
            if (i + 1 < v.size() && v[i + 1] == '%') {
              msg += '%';
              ++i;
              continue;
            }
            refuse(args.front(), "assertion message with a format specifier");
          }
          char ch = c;
          // \" and \\ are their characters; another escape (\n, \t, an
          // octal code) is refused.
          if (c == '\\') {
            if (i + 1 < v.size() && (v[i + 1] == '"' || v[i + 1] == '\\'))
              ch = v[++i];
            else
              refuse(args.front(), "assertion message with an escape");
          }
          if (static_cast<unsigned char>(ch) < 0x20 ||
              static_cast<unsigned char>(ch) > 0x7e)
            refuse(args.front(),
                   "assertion message with a non-printable character");
          msg += ch;
          if (ch == '"') msg += '"';
        }
      }
    }
    if (m_combAssert) {
      if (const std::string x = notSignal(a->Expr()); !x.empty())
        refuse(a->Expr(), x.rfind("loop:", 0) == 0
                              ? "immediate assertion in a combinational "
                                "process that reads a loop variable: " +
                                    x.substr(5)
                              : "immediate assertion in a combinational "
                                "process that reads a process variable: " +
                                    x);
      if (!m_loopVars.empty())
        refuse(a, "immediate assertion in a loop of a combinational process");
      for (const Guard& gd : m_guards)
        if (!gd.bad.empty())
          refuse(a,
                 "immediate assertion in a combinational process under a "
                 "condition that reads a process variable: " +
                     gd.bad);
    }
    const std::string text =
        "assert " + cond(a->Expr()) +
        (e != nullptr && !msg.empty() ? " report \"" + msg + "\"" : "") +
        " severity " + sev + ";  -- " +
        std::filesystem::path(std::string(a->VpiFile())).filename().string() +
        ":" + std::to_string(a->VpiLineNo()) + "\n";
    if (!m_combAssert) return text;
    std::string g;
    for (const Guard& gd : m_guards) g += (g.empty() ? "" : " and ") + gd.text;
    if (g.empty())
      m_postponed += "    " + text;
    else
      m_postponed += "    if " + g + " then\n      " + text + "    end if;\n";
    return "";
  }

  // The first name an expression reads that is not a signal: a process
  // variable (an object the process writes), a loop variable ("loop:j"),
  // another object; "" if none.
  std::string notSignal(const any* e) {
    if (e == nullptr) return "";
    switch (e->UhdmType()) {
      case uhdmhier_path:
        if (ifcRef(e) || genRefObj(e) || xmrObj(e, false)) return "";
        return std::string(e->VpiName());
      case uhdmref_obj:
      case uhdmbit_select:
      case uhdmpart_select:
      case uhdmindexed_part_select:
      case uhdmvar_select: {
        if (enumOf(e) || paramOf(e)) return "";
        if (const ref_obj* ro = any_cast<const ref_obj*>(e);
            ro && (m_loopVars.count(ro->Actual_group()) ||
                   m_loopVarByName.count(std::string(ro->VpiName()))))
          return "loop:" + std::string(e->VpiName());
        if (bool loop = false; !intSelBase(e, &loop).empty())
          return loop ? "loop:" + std::string(e->VpiName()) : "";
        try {
          const Obj& o = refObj(e);
          if (o.variable || m_procVars.count(o.name)) return o.name;
          if (const ref_obj* r = any_cast<const ref_obj*>(e);
              r && m_locals.count(r->Actual_group()))
            return o.name;
        } catch (const Refusal&) {
          return std::string(e->VpiName());
        }
        std::string x;
        if (const bit_select* b = any_cast<const bit_select*>(e))
          x = notSignal(b->VpiIndex());
        if (const part_select* p = any_cast<const part_select*>(e))
          if (x.empty()) x = notSignal(p->Left_range());
        if (const part_select* p = any_cast<const part_select*>(e))
          if (x.empty()) x = notSignal(p->Right_range());
        if (const indexed_part_select* p =
                any_cast<const indexed_part_select*>(e))
          if (x.empty()) x = notSignal(p->Base_expr());
        if (const var_select* v = any_cast<const var_select*>(e))
          if (v->Exprs())
            for (const any* y : *v->Exprs())
              if (x.empty()) x = notSignal(y);
        return x;
      }
      default:
        break;
    }
    if (const operation* o = any_cast<const operation*>(e))
      if (o->Operands())
        for (const any* a : *o->Operands())
          if (std::string x = notSignal(unTag(a)); !x.empty()) return x;
    if (const any* a = castArg(e)) return notSignal(a);
    if (const tf_call* fc = any_cast<const tf_call*>(e))
      if (fc->Tf_call_args())
        for (const any* a : *fc->Tf_call_args())
          if (std::string x = notSignal(a); !x.empty()) return x;
    return "";
  }

  // A condition around an assertion of a combinational process.
  struct Guard {
    std::string text;  // a VHDL boolean
    std::string bad;   // what it reads that is not a signal, if any
  };

  // Pushes the guard of a branch of a combinational process while its
  // statements are translated.
  struct GuardScope {
    GuardScope(std::vector<Guard>& v, bool on, Guard g) : v_(v), on_(on) {
      if (on_) v_.push_back(std::move(g));
    }
    ~GuardScope() {
      if (on_) v_.pop_back();
    }
    GuardScope(const GuardScope&) = delete;
    GuardScope& operator=(const GuardScope&) = delete;
    std::vector<Guard>& v_;
    bool on_;
  };

  static bool isString(const any* x) {
    const constant* k = any_cast<const constant*>(x);
    return k != nullptr && k->VpiConstType() == vpiStringConst &&
           k->VpiValue().rfind("STRING:", 0) == 0;
  }

  void stmt(const any* s, int d, std::string& out, bool blocking) {
    if (s == nullptr) {
      out += ind(d) + "null;\n";
      return;
    }
    switch (s->UhdmType()) {
      case uhdmbegin:
      case uhdmnamed_begin: {
        const auto* v = s->UhdmType() == uhdmbegin
                            ? any_cast<const begin*>(s)->Stmts()
                            : any_cast<const named_begin*>(s)->Stmts();
        const scope* sc = any_cast<const scope*>(s);
        if (sc && sc->Variables())
          for (const variables* lv : *sc->Variables()) {
            if (m_locals.count(lv) || objOf(lv) || m_loopOnly.count(lv))
              continue;
            if (m_fnCur) {
              // Of a function: its body's of the names of its own are its
              // own; one that nothing reads or writes is left out.
              const task_func* f = m_fnCur->decl;
              if (f && f->Stmt() == s &&
                  m_fnNames.count(
                      vname(m_fnCur->raw + "_" + std::string(lv->VpiName()))))
                continue;
              if (!refersTo(s, lv)) continue;
              refuse(lv, "variable of a block of a function or a task");
            }
            refuse(lv, "variable of a block out of a process");
          }
        // Its automatic variables, set at each entry.
        if (const auto it = m_localEntry.find(s); it != m_localEntry.end()) {
          std::string e = it->second;
          for (size_t i = 0; i < e.size();) {
            const size_t n = e.find('\n', i);
            out += ind(d) + e.substr(i, n - i + 1);
            i = n + 1;
          }
        }
        if ((v == nullptr || v->empty()) && !m_localEntry.count(s))
          out += ind(d) + "null;\n";
        if (v)
          for (const any* x : *v) stmt(x, d, out, blocking);
        return;
      }
      case uhdmnull_stmt:
        out += ind(d) + "null;\n";
        return;
      case uhdmimmediate_assert:
        // Of a combinational process, it goes to a postponed process.
        if (const std::string t =
                immediateAssert(any_cast<const immediate_assert*>(s));
            !t.empty())
          out += ind(d) + t;
        return;
      case uhdmreturn_stmt: {
        if (m_fnCur == nullptr) refuse(s, "return outside a function");
        if (m_fnCur->task) {
          out += ind(d) + "return;\n";
          return;
        }
        const Obj& res = m_fnCur->res;
        if (const any* v = any_cast<const return_stmt*>(s)->VpiCondition()) {
          Target t;
          t.text = res.name;
          t.width = res.sh.width;
          t.bit = res.sh.k != Shape::Vec;
          t.ts = res.ts;
          out += ind(d) + res.name + " := " + value(t, v) + ";\n";
        }
        out += ind(d) + "return " + res.name + ";\n";
        return;
      }
      case uhdmfor_stmt:
        forLoop(any_cast<const for_stmt*>(s), d, out, blocking);
        return;
      case uhdmfunc_call:
      case uhdmtask_call: {
        const tf_call* tc = any_cast<const tf_call*>(s);
        const auto it = m_fns.find(
            s->UhdmType() == uhdmtask_call
                ? static_cast<const any*>(any_cast<const task_call*>(s)->Task())
                : any_cast<const func_call*>(s)->Function());
        if (it == m_fns.end() || !it->second.task)
          refuse(s, "call of a task that is not of the module");
        const Fn& t = it->second;
        // Its outputs are written at its return, as blocking assignments.
        if (!blocking) refuse(s, "task call in a clocked process");
        const size_t n = tc->Tf_call_args() ? tc->Tf_call_args()->size() : 0;
        if (n != t.args.size())
          refuse(s, "call with arguments left to their defaults");
        std::string call = t.name;
        for (size_t i = 0; i < n; i++) {
          const any* a = tc->Tf_call_args()->at(i);
          std::string at;
          if (t.outs[i]) {
            // An output: a whole object of the width of the formal (a VHDL
            // out parameter has the subtype of its actual).
            if (a->UhdmType() != uhdmref_obj)
              refuse(a, "task output to a part of an object");
            const Obj& o = refObj(a);
            const auto w = m_widths.find(o.name);
            const auto fw = m_widths.find(t.args[i].name);
            if (o.isArray || o.sh.k != t.args[i].sh.k ||
                (o.sh.k == Shape::Vec &&
                 (w == m_widths.end() || fw == m_widths.end() ||
                  w->second != fw->second)))
              refuse(a, "task output to an object of another width");
            at = target(a, true).text;
          } else {
            Target f;
            f.text = t.args[i].name;
            f.width = t.args[i].sh.width;
            f.bit = t.args[i].sh.k != Shape::Vec;
            at = value(f, a);
          }
          call += std::string(i ? ", " : "(") + at;
        }
        if (n) call += ")";
        out += ind(d) + call + ";\n";
        return;
      }
      case uhdmassignment: {
        const assignment* a = any_cast<const assignment*>(s);
        if (a->VpiOpType() != vpiAssignmentOp && a->VpiOpType() != 0)
          refuse(s, "compound assignment");
        if (a->Delay_control() || a->Event_control())
          refuse(s, "assignment with a delay");
        // The initializer of a variable of a block: of a static one, its
        // initial value; of an automatic one, set at each entry.
        if (m_locals.count(a->Lhs())) {
          const any* lv = a->Lhs();
          if (!any_cast<const variables*>(lv)->VpiAutomatic()) return;
          const Obj& o = m_objs.at(lv);
          Target t;
          t.text = o.name;
          t.width =
              o.sh.k == Shape::Vec ? std::to_string(m_widths.at(o.name)) : "1";
          t.bit = o.sh.k != Shape::Vec;
          t.ts = o.ts;
          out += ind(d) + o.name + " := " + value(t, a->Rhs()) + ";\n";
          return;
        }
        // A variable of a block: written as it is read, at once.
        const bool local = m_locals.count(writtenObj(a->Lhs())) != 0;
        if (local && !a->VpiBlocking())
          refuse(s, "non-blocking assignment to a variable of a block");
        if (!local && a->VpiBlocking() != blocking)
          refuse(s, blocking ? "non-blocking assignment in a combinational "
                               "process"
                             : "blocking assignment in a clocked process");
        const Target t = target(a->Lhs(), true);
        const std::string op = blocking || local ? " := " : " <= ";
        const std::string line = t.text + op + value(t, a->Rhs()) + ";\n";
        int dd = d;
        for (const std::string& l : t.loops)
          out += ind(dd++) + "for " + l + " loop\n";
        if (!t.guard.empty())
          out += ind(dd) + "if " + t.guard + " then\n" + ind(dd + 1) + line +
                 ind(dd) + "end if;\n";
        else
          out += ind(dd) + line;
        for (size_t j = 0; j < t.loops.size(); j++)
          out += ind(--dd) + "end loop;\n";
        return;
      }
      case uhdmif_stmt: {
        const if_stmt* i = any_cast<const if_stmt*>(s);
        if (i->VpiQualifier()) refuse(s, "unique / priority if");
        const std::string c = cond(i->VpiCondition());
        out += ind(d) + "if " + c + " then\n";
        {
          GuardScope g(m_guards, m_combAssert,
                       {c, m_combAssert ? notSignal(i->VpiCondition()) : ""});
          stmt(i->VpiStmt(), d + 1, out, blocking);
        }
        out += ind(d) + "end if;\n";
        return;
      }
      case uhdmif_else: {
        const if_else* i = any_cast<const if_else*>(s);
        if (i->VpiQualifier()) refuse(s, "unique / priority if");
        const std::string c = cond(i->VpiCondition());
        const std::string bad =
            m_combAssert ? notSignal(i->VpiCondition()) : "";
        out += ind(d) + "if " + c + " then\n";
        {
          GuardScope g(m_guards, m_combAssert, {c, bad});
          stmt(i->VpiStmt(), d + 1, out, blocking);
        }
        out += ind(d) + "else\n";
        {
          GuardScope g(m_guards, m_combAssert, {"(not " + c + ")", bad});
          stmt(i->VpiElseStmt(), d + 1, out, blocking);
        }
        out += ind(d) + "end if;\n";
        return;
      }
      case uhdmcase_stmt: {
        const case_stmt* c = any_cast<const case_stmt*>(s);
        if (c->VpiCaseType() != vpiCaseExact) refuse(s, "casez / casex");
        if (c->VpiQualifier()) refuse(s, "unique / priority case");
        // The widest of the selector and the items.
        std::string m = width(c->VpiCondition());
        const case_item* deflt = nullptr;
        if (c->Case_items())
          for (const case_item* ci : *c->Case_items()) {
            if (ci->VpiExprs() == nullptr || ci->VpiExprs()->empty()) {
              deflt = ci;
              continue;
            }
            for (const any* x : *ci->VpiExprs()) m = maxw(m, width(x));
          }
        bool cs = sgn(c->VpiCondition());
        if (c->Case_items())
          for (const case_item* ci : *c->Case_items())
            if (ci->VpiExprs())
              for (const any* x : *ci->VpiExprs()) cs = cs && sgn(x);
        const std::string sel = exs(c->VpiCondition(), m, cs);
        // For the assertions of a combinational process: what the selector
        // and the items read that is not a signal, and the tests so far.
        std::string bad;
        if (m_combAssert) {
          bad = notSignal(c->VpiCondition());
          if (c->Case_items())
            for (const case_item* ci : *c->Case_items())
              if (ci->VpiExprs())
                for (const any* x : *ci->VpiExprs())
                  if (bad.empty()) bad = notSignal(x);
        }
        std::string before;  // "not (t1) and not (t2) ..."
        auto notBefore = [&]() { return before; };
        auto guarded = [&](const std::string& t) {
          return before.empty() ? t : before + " and " + t;
        };
        bool first = true;
        // Every 2-state value of the selector has an item: as synthesis
        // reads it, the last item is the else branch (no latch). Only a
        // selector with X or Z bits tells them apart.
        const case_item* last = nullptr;
        if (!deflt && coversAll(c)) last = c->Case_items()->back();
        if (c->Case_items())
          for (const case_item* ci : *c->Case_items()) {
            if (ci == deflt) continue;
            if (ci == last && !first) {
              out += ind(d) + "else\n";
              GuardScope g(m_guards, m_combAssert,
                           {"(" + notBefore() + ")", bad});
              stmt(ci->Stmt(), d + 1, out, blocking);
              continue;
            }
            std::string test;
            for (const any* x : *ci->VpiExprs())
              test += (test.empty() ? "" : " or ") + std::string("(") + sel +
                      " = " + exs(x, m, cs) + ")";
            out += ind(d) + (first ? "if " : "elsif ") + test + " then\n";
            {
              GuardScope g(m_guards, m_combAssert,
                           {"(" + guarded("(" + test + ")") + ")", bad});
              stmt(ci->Stmt(), d + 1, out, blocking);
            }
            before += (before.empty() ? "" : " and ") + std::string("(not (") +
                      test + "))";
            first = false;
          }
        if (first) {
          stmt(deflt ? deflt->Stmt() : nullptr, d, out, blocking);
          return;
        }
        if (deflt) {
          out += ind(d) + "else\n";
          GuardScope g(m_guards, m_combAssert, {"(" + notBefore() + ")", bad});
          stmt(deflt->Stmt(), d + 1, out, blocking);
        }
        out += ind(d) + "end if;\n";
        return;
      }
      case uhdmsys_func_call:
        sysTask(any_cast<const sys_func_call*>(s), d, out);
        return;
      default:
        refuse(s, "statement " + std::string(UhdmName(s->UhdmType())));
    }
  }

  // The int / integer variables of a module or of its functions declared
  // out of their loops that are read and written only by the loops over
  // them (initialization, condition, step and body).
  std::set<const any*> loopOnlyVars(
      const module_inst* m,
      const std::vector<const task_func*>* pkgFs = nullptr) {
    // Of a package (no module): its functions.
    std::vector<const task_func*> tfs;
    if (pkgFs) {
      tfs = *pkgFs;
    } else if (m->Task_funcs()) {
      tfs.assign(m->Task_funcs()->begin(), m->Task_funcs()->end());
    }
    std::set<const any*> cand, outside;
    auto addVars = [&](const VectorOfvariables* vs) {
      if (vs)
        for (const variables* v : *vs)
          if ((v->UhdmType() == uhdmint_var ||
               v->UhdmType() == uhdminteger_var) &&
              v->Expr() == nullptr)
            cand.insert(v);
    };
    if (m) addVars(m->Variables());
    for (const task_func* tf : tfs) addVars(tf->Variables());
    // A module's `integer i;` is a net of an integer type.
    if (m && m->Nets())
      for (const nets* n : *m->Nets())
        if (intTs(n)) cand.insert(n);
    if (cand.empty()) return cand;
    std::set<const any*> ctl;
    const task_func* scope = nullptr;
    // An unbound reference: the variable of its name of the subroutine
    // scanned, else of the module.
    auto resolve = [&](const any* x, const any* act) -> const any* {
      if (act) return act;
      return varByName(m, scope, x->VpiName());
    };
    std::function<void(const any*)> scan = [&](const any* x) {
      if (x == nullptr) return;
      if (const any* act = nullptr; isRef(x, &act)) {
        act = resolve(x, act);
        if (cand.count(act) && !ctl.count(act)) outside.insert(act);
        return;
      }
      switch (x->UhdmType()) {
        case uhdmfor_stmt: {
          const for_stmt* f = any_cast<const for_stmt*>(x);
          const any* v = nullptr;
          if (f->VpiForInitStmts() && f->VpiForInitStmts()->size() == 1)
            if (const assignment* a =
                    any_cast<const assignment*>(f->VpiForInitStmts()->front()))
              if (isRef(a->Lhs(), &v)) v = resolve(a->Lhs(), v);
          const bool added = v && cand.count(v) && ctl.insert(v).second;
          if (f->VpiForInitStmts())
            for (const any* y : *f->VpiForInitStmts()) scan(y);
          scan(f->VpiCondition());
          if (f->VpiForIncStmts())
            for (const any* y : *f->VpiForIncStmts()) scan(y);
          scan(f->VpiStmt());
          if (added) ctl.erase(v);
          return;
        }
        case uhdmassignment:
          scan(any_cast<const assignment*>(x)->Lhs());
          scan(any_cast<const assignment*>(x)->Rhs());
          return;
        case uhdmbegin:
          if (const auto* v = any_cast<const begin*>(x)->Stmts())
            for (const any* y : *v) scan(y);
          return;
        case uhdmif_stmt:
          scan(any_cast<const if_stmt*>(x)->VpiCondition());
          scan(any_cast<const if_stmt*>(x)->VpiStmt());
          return;
        case uhdmif_else:
          scan(any_cast<const if_else*>(x)->VpiCondition());
          scan(any_cast<const if_else*>(x)->VpiStmt());
          scan(any_cast<const if_else*>(x)->VpiElseStmt());
          return;
        case uhdmcase_stmt: {
          const case_stmt* c = any_cast<const case_stmt*>(x);
          scan(c->VpiCondition());
          if (c->Case_items())
            for (const case_item* ci : *c->Case_items()) {
              if (ci->VpiExprs())
                for (const any* y : *ci->VpiExprs()) scan(y);
              scan(ci->Stmt());
            }
          return;
        }
        case uhdmreturn_stmt:
          scan(any_cast<const return_stmt*>(x)->VpiCondition());
          return;
        case uhdmevent_control:
          scan(any_cast<const event_control*>(x)->VpiCondition());
          scan(any_cast<const event_control*>(x)->Stmt());
          return;
        case uhdmbit_select:
          scan(any_cast<const bit_select*>(x)->VpiIndex());
          break;
        case uhdmpart_select:
          scan(any_cast<const part_select*>(x)->Left_range());
          scan(any_cast<const part_select*>(x)->Right_range());
          break;
        case uhdmindexed_part_select:
          scan(any_cast<const indexed_part_select*>(x)->Base_expr());
          scan(any_cast<const indexed_part_select*>(x)->Width_expr());
          break;
        case uhdmvar_select:
          if (const VectorOfexpr* v = any_cast<const var_select*>(x)->Exprs())
            for (const any* y : *v) scan(y);
          break;
        case uhdmhier_path:
          if (const auto* v = any_cast<const hier_path*>(x)->Path_elems())
            for (const any* y : *v) scan(y);
          return;
        // Generate statements and their items.
        case uhdmgen_for:
          scan(any_cast<const gen_for*>(x)->VpiStmt());
          return;
        case uhdmgen_if:
          scan(any_cast<const gen_if*>(x)->VpiCondition());
          scan(any_cast<const gen_if*>(x)->VpiStmt());
          return;
        case uhdmgen_if_else:
          scan(any_cast<const gen_if_else*>(x)->VpiCondition());
          scan(any_cast<const gen_if_else*>(x)->VpiStmt());
          scan(any_cast<const gen_if_else*>(x)->VpiElseStmt());
          return;
        case uhdmnamed_begin:
          if (const auto* v = any_cast<const named_begin*>(x)->Stmts())
            for (const any* y : *v) scan(y);
          return;
        case uhdmref_module:
          if (const auto* v = any_cast<const ref_module*>(x)->Ports())
            for (const port* pt : *v) scan(pt->High_conn());
          return;
        case uhdmcont_assign:
          scan(any_cast<const cont_assign*>(x)->Lhs());
          scan(any_cast<const cont_assign*>(x)->Rhs());
          return;
        case uhdmalways:
          scan(any_cast<const always*>(x)->Stmt());
          return;
        default:
          break;
      }
      // A select of the variable itself (`i[3:0]`) reads it.
      if (const any* a = selectActual(x))
        if (cand.count(a) && !ctl.count(a)) outside.insert(a);
      if (const operation* o = any_cast<const operation*>(x))
        if (o->Operands())
          for (const any* y : *o->Operands()) scan(unTag(y));
      if (const tf_call* c = any_cast<const tf_call*>(x))
        if (c->Tf_call_args())
          for (const any* y : *c->Tf_call_args()) scan(y);
    };
    if (m && m->Cont_assigns())
      for (const cont_assign* ca : *m->Cont_assigns()) {
        scan(ca->Lhs());
        scan(ca->Rhs());
      }
    if (m && m->Process()) {
      for (const process_stmt* p : *m->Process()) {
        if (const always* al = any_cast<const always*>(p)) {
          scan(al->Stmt());
        } else if (const initial* in = any_cast<const initial*>(p)) {
          scan(in->Stmt());
        }
      }
    }
    if (m && m->Gen_stmts())
      for (const any* g : *m->Gen_stmts()) scan(g);
    for (const task_func* tf : tfs) {
      scope = tf;
      scan(tf->Stmt());
      scope = nullptr;
    }
    if (m && m->Ref_modules())
      for (const ref_module* rm : *m->Ref_modules())
        if (rm->Ports())
          for (const port* pt : *rm->Ports()) scan(pt->High_conn());
    for (const any* o : outside) cand.erase(o);
    return cand;
  }

  // Of a reference, `ref_obj` or (a target of the procedural code of a
  // function) `ref_var`: whether it is one, and its object.
  static bool isRef(const any* x, const any** actual) {
    if (x == nullptr) return false;
    if (x->UhdmType() == uhdmref_obj) {
      *actual = any_cast<const ref_obj*>(x)->Actual_group();
      return true;
    }
    if (x->UhdmType() == uhdmref_var) {
      *actual = any_cast<const ref_var*>(x)->Actual_group();
      return true;
    }
    return false;
  }

  // Of a loop variable, an int or integer: its type, or null.
  const typespec* intTs(const any* v) const {
    const ref_typespec* rt = nullptr;
    if (v->UhdmType() == uhdmint_var || v->UhdmType() == uhdminteger_var)
      rt = any_cast<const variables*>(v)->Typespec();
    else if (v->UhdmType() == uhdmlogic_net)
      rt = any_cast<const logic_net*>(v)->Typespec();
    else
      return nullptr;
    const typespec* ts = actualTs(rt);
    if (ts == nullptr) return nullptr;
    if (ts->UhdmType() == uhdmint_typespec ||
        ts->UhdmType() == uhdminteger_typespec)
      return ts;
    return nullptr;
  }

  // The variable of a name of a subroutine, else of the module.
  static const any* varByName(const module_inst* m, const task_func* tf,
                              std::string_view n) {
    if (tf) {
      if (tf->Variables())
        for (const variables* v : *tf->Variables())
          if (v->VpiName() == n) return v;
      if (tf->Io_decls())
        for (const io_decl* d : *tf->Io_decls())
          if (d->VpiName() == n) return d;
    }
    if (m == nullptr) return nullptr;
    if (m->Variables())
      for (const variables* v : *m->Variables())
        if (v->VpiName() == n) return v;
    if (m->Nets())
      for (const nets* v : *m->Nets())
        if (v->VpiName() == n) return v;
    return nullptr;
  }

  static const any* selectActual(const any* x) {
    if (const bit_select* b = any_cast<const bit_select*>(x))
      return b->Actual_group();
    if (const part_select* p = any_cast<const part_select*>(x))
      return p->Actual_group();
    if (const indexed_part_select* p = any_cast<const indexed_part_select*>(x))
      return p->Actual_group();
    if (const var_select* v = any_cast<const var_select*>(x))
      return v->Actual_group();
    return nullptr;
  }

  // `for (int i = A; i < B; i++) body`: a VHDL for loop of a parameter
  // that stands for i, an integer in the expressions of the body.  Its
  // variable is declared by the loop (no value after it), signed, and not
  // written by the body; the bounds are integers of constants and
  // parameters, the step 1 or -1 toward the bound.
  // The header of a loop, `for (i = A; i < B; i++)`: its comparison,
  // bound, step and VHDL range.
  struct Head {
    int op = 0;
    const any* bound = nullptr;
    int step = 0;
    bool up = true;
    std::string range;
  };

  Head loopHead(const any* at, const any* var, const any* from, const any* cond,
                const any* inc) {
    Head h;
    auto isVar = [&](const any* e) {
      const any* a = nullptr;
      return isRef(e, &a) &&
             (a == var || (a == nullptr && e->VpiName() == var->VpiName()));
    };
    // The condition: i < B, i <= B, i > B, i >= B (or B > i, ...).
    const operation* c = any_cast<const operation*>(cond);
    if (c == nullptr || c->Operands() == nullptr || c->Operands()->size() != 2)
      refuse(at, "loop condition that is not a comparison of its variable");
    int op = c->VpiOpType();
    const any* bound = nullptr;
    if (isVar(c->Operands()->at(0))) {
      bound = c->Operands()->at(1);
    } else if (isVar(c->Operands()->at(1))) {
      bound = c->Operands()->at(0);
      op = op == vpiLtOp   ? vpiGtOp
           : op == vpiLeOp ? vpiGeOp
           : op == vpiGtOp ? vpiLtOp
           : op == vpiGeOp ? vpiLeOp
                           : op;
    }
    if (bound == nullptr || !intOnly(bound))
      refuse(at, "loop condition that is not a comparison of its variable");
    // The step.
    int step = 0;
    if (inc) {
      if (const operation* o = any_cast<const operation*>(inc)) {
        if (o->Operands() && o->Operands()->size() == 1 &&
            isVar(o->Operands()->front())) {
          if (o->VpiOpType() == vpiPostIncOp || o->VpiOpType() == vpiPreIncOp)
            step = 1;
          if (o->VpiOpType() == vpiPostDecOp || o->VpiOpType() == vpiPreDecOp)
            step = -1;
        }
      } else if (const assignment* a = any_cast<const assignment*>(inc)) {
        int64_t k = 0;
        if (isVar(a->Lhs())) {
          if (a->VpiOpType() == vpiAddOp && constEval(a->Rhs(), k) && k == 1)
            step = 1;
          if (a->VpiOpType() == vpiSubOp && constEval(a->Rhs(), k) && k == 1)
            step = -1;
          const operation* r = any_cast<const operation*>(a->Rhs());
          if ((a->VpiOpType() == vpiAssignmentOp || a->VpiOpType() == 0) && r &&
              r->Operands() && r->Operands()->size() == 2 &&
              isVar(r->Operands()->at(0)) &&
              constEval(r->Operands()->at(1), k) && k == 1) {
            if (r->VpiOpType() == vpiAddOp) step = 1;
            if (r->VpiOpType() == vpiSubOp) step = -1;
          }
        }
      }
    }
    if (step == 0) refuse(at, "loop of a step that is not 1 or -1");
    const bool up = op == vpiLtOp || op == vpiLeOp;
    if (!(up || op == vpiGtOp || op == vpiGeOp) || (step > 0) != up)
      refuse(at, "loop condition that is not a comparison of its variable");
    const std::string a = intex(from), b = intex(bound);
    std::string& range = h.range;
    switch (op) {
      case vpiLtOp:
        range = a + " to " + b + " - 1";
        break;
      case vpiLeOp:
        range = a + " to " + b;
        break;
      case vpiGtOp:
        range = a + " downto " + b + " + 1";
        break;
      default:
        range = a + " downto " + b;
        break;
    }
    h.op = op;
    h.bound = bound;
    h.step = step;
    h.up = up;
    return h;
  }

  void forLoop(const for_stmt* f, int d, std::string& out, bool blocking) {
    const any* var = nullptr;
    const any* from = nullptr;
    if (f->VpiForInitStmts() && f->VpiForInitStmts()->size() == 1)
      if (const assignment* a =
              any_cast<const assignment*>(f->VpiForInitStmts()->front())) {
        var = a->Lhs();
        from = a->Rhs();
      }
    if (var == nullptr || from == nullptr)
      refuse(f, "loop of no single initialization");
    // A variable declared out of the loop: only loops over it use it.
    if (const any* a = nullptr; isRef(var, &a)) {
      if (a == nullptr && m_module)
        a = varByName(m_module, m_fnCur ? m_fnCur->decl : nullptr,
                      var->VpiName());
      if (a == nullptr || !m_loopOnly.count(a))
        refuse(f, "loop over a variable read or written out of its loops");
      var = a;
    }
    const typespec* vts = intTs(var);
    if (vts == nullptr)
      refuse(f, "loop over a variable that is not an int or an integer");
    if (m_loopVars.count(var))
      refuse(f, "loop over the variable of a loop around it");
    const logic_net* vn = any_cast<const logic_net*>(var);
    const bool unsignedVar = !tsSigned(vts) && !(vn && vn->VpiSigned());
    if (!intOnly(from)) refuse(from, "loop bound that is not an integer");
    const any* inc = f->VpiForIncStmts() && f->VpiForIncStmts()->size() == 1
                         ? f->VpiForIncStmts()->front()
                         : nullptr;
    const Head h = loopHead(f, var, from, f->VpiCondition(), inc);
    const int op = h.op;
    const any* bound = h.bound;
    const bool up = h.up;
    std::set<const any*> w;
    written(f->VpiStmt(), w);
    if (w.count(var)) refuse(f, "loop whose body writes its variable");
    const std::string k = "sv_loop" + std::to_string(++m_loopCount);
    const std::string& range = h.range;
    const std::string raw(var->VpiName());
    const auto prevName = m_loopVarByName.find(raw);
    const std::string saved =
        prevName == m_loopVarByName.end() ? std::string() : prevName->second;
    m_loopVars[var] = k;
    m_loopVarByName[raw] = k;
    if (unsignedVar) m_loopUnsigned.insert(k);
    // Its ends, when known: the last value is the bound (<= >=) or next to it.
    if (int64_t va = 0, vb = 0; !readsModuleParam(from) &&
                                !readsModuleParam(bound) && !readsLoop(from) &&
                                !readsLoop(bound) && constEval(from, va) &&
                                constEval(bound, vb)) {
      const int64_t last = op == vpiLtOp ? vb - 1 : op == vpiGtOp ? vb + 1 : vb;
      if (up ? va <= last : va >= last) m_loopRange[k] = {va, last};
    }
    out += ind(d) + "for " + k + " in " + range + " loop\n";
    try {
      stmt(f->VpiStmt(), d + 1, out, blocking);
    } catch (...) {
      m_loopVars.erase(var);
      if (saved.empty())
        m_loopVarByName.erase(raw);
      else
        m_loopVarByName[raw] = saved;
      throw;
    }
    out += ind(d) + "end loop;\n";
    m_loopVars.erase(var);
    if (saved.empty())
      m_loopVarByName.erase(raw);
    else
      m_loopVarByName[raw] = saved;
  }

  // A continuous assignment: a concurrent signal assignment.
  std::string contAssign(const cont_assign* ca,
                         std::map<const any*, int>& drivers) {
    if (ca->Delay()) refuse(ca, "assignment with a delay");
    // A strength changes the value only with another driver, but
    // highz0 / highz1 drive Z.
    for (const int st : {ca->VpiStrength0(), ca->VpiStrength1()})
      if (st == vpiHighZ) refuse(ca, "assignment of a highz strength");
    const Target t = target(ca->Lhs(), false);
    if (const any* w = writtenObj(ca->Lhs())) drivers[w]++;
    return "  " + t.text + " <= " + value(t, ca->Rhs()) + ";\n";
  }

  // A process, of the signals no other process or continuous assignment
  // writes.
  // ------------------------------------------------ initial processes

  // The values the initial processes give at time 0, by the name of the
  // object: of a vector its bits, MSB first ('?' of a bit none sets), of an
  // array its elements by index.
  struct Init {
    const process_stmt* by = nullptr;
    int64_t n = 0;  // the width of the object, or of an element
    std::string bits;
    std::map<int64_t, std::string> elems;
  };

  // The declaration of the object `name` of the module and its type.
  const typespec* declTs(const any* at, std::string_view name,
                         const any** decl) {
    const any* o = varByName(m_module, nullptr, name);
    const typespec* ts = nullptr;
    if (const variables* v = any_cast<const variables*>(o))
      ts = actualTs(v->Typespec());
    else if (const nets* n = any_cast<const nets*>(o))
      ts = actualTs(n->Typespec());
    // A port's type is the port's.
    if (m_module->Ports())
      for (const port* p : *m_module->Ports())
        if (p->VpiName() == name) {
          if (o == nullptr) o = p;
          if (const typespec* pt = actualTs(p->Typespec())) ts = pt;
        }
    if (o == nullptr)
      refuse(at, "initial assignment to an object that is not a signal");
    *decl = o;
    return ts;
  }

  // A condition of constants: a comparison or a logical operation of them.
  bool condEval(const any* e, int64_t& v) {
    if (const operation* o = any_cast<const operation*>(e))
      if (o->Operands()) {
        const VectorOfany& x = *o->Operands();
        int64_t a = 0, b = 0;
        const int t = o->VpiOpType();
        if (x.size() == 1 && t == vpiNotOp && condEval(x[0], a)) {
          v = !a;
          return true;
        }
        if (x.size() == 2 && condEval(x[0], a) && condEval(x[1], b)) {
          switch (t) {
            case vpiEqOp:
              v = a == b;
              return true;
            case vpiNeqOp:
              v = a != b;
              return true;
            case vpiLtOp:
              v = a < b;
              return true;
            case vpiLeOp:
              v = a <= b;
              return true;
            case vpiGtOp:
              v = a > b;
              return true;
            case vpiGeOp:
              v = a >= b;
              return true;
            case vpiLogAndOp:
              v = a && b;
              return true;
            case vpiLogOrOp:
              v = a || b;
              return true;
            default:
              break;
          }
        }
      }
    if (const parameter* q = paramOf(e))
      if (const auto it = m_paramValues.find(q); it != m_paramValues.end()) {
        v = it->second;
        return true;
      }
    return intOnly(e) && constEval(e, v);
  }

  // Whether every elaborated instance of the module has its parameters at
  // their values here: the values of its initial processes are its
  // instances' too.
  bool paramsAtDefaults() {
    if (m_module == nullptr) return false;
    const auto it = m_elabByDef.find(std::string(m_module->VpiDefName()));
    if (it == m_elabByDef.end()) return false;
    for (const module_inst* e : it->second)
      if (e->Param_assigns())
        for (const param_assign* pa : *e->Param_assigns()) {
          const auto q = m_paramByName.find(std::string(pa->Lhs()->VpiName()));
          if (q == m_paramByName.end()) continue;
          const auto d = m_paramValues.find(q->second);
          int64_t v = 0;
          if (d == m_paramValues.end()) return false;
          std::string b;
          if (constEval(pa->Rhs(), v)) {
            if (v != d->second) return false;
          } else {
            return false;
          }
        }
    return true;
  }

  // Interprets a statement of an initial process into m_inits.
  void initStmt(const process_stmt* p, const any* s, int& budget) {
    if (s == nullptr) return;
    if (--budget < 0) refuse(p, "initial process of too many steps");
    switch (s->UhdmType()) {
      case uhdmbegin:
      case uhdmnamed_begin: {
        const scope* sc = any_cast<const scope*>(s);
        if (sc && sc->Variables() && !sc->Variables()->empty())
          refuse(s, "initial process that declares a variable");
        const VectorOfany* ss = s->UhdmType() == uhdmbegin
                                    ? any_cast<const UHDM::begin*>(s)->Stmts()
                                    : any_cast<const named_begin*>(s)->Stmts();
        if (ss)
          for (const any* x : *ss) initStmt(p, x, budget);
        return;
      }
      case uhdmassignment: {
        const assignment* a = any_cast<const assignment*>(s);
        if (a->VpiOpType() != vpiAssignmentOp && a->VpiOpType() != 0)
          refuse(s, "initial compound assignment");
        if (a->Delay_control() || a->Event_control())
          refuse(s, "initial process with a delay or an event control");
        // Of a package variable: its package signal's initial value.
        if (const ref_obj* r = any_cast<const ref_obj*>(a->Lhs()))
          if (const any* c = pkgVarOf(r->Actual_group())) {
            if (!m_pkgInitText.count(c) || !m_pkgVars.count(c))
              refuse(s,
                     "initial assignment to a package variable that is "
                     "not translated");
            return;
          }
        initAssign(p, a);
        return;
      }
      case uhdmif_stmt:
      case uhdmif_else: {
        const any* cond = s->UhdmType() == uhdmif_stmt
                              ? any_cast<const if_stmt*>(s)->VpiCondition()
                              : any_cast<const if_else*>(s)->VpiCondition();
        int64_t v = 0;
        if (!condEval(cond, v))
          refuse(s, "initial condition that is not of constants");
        if (s->UhdmType() == uhdmif_stmt) {
          if (v) initStmt(p, any_cast<const if_stmt*>(s)->VpiStmt(), budget);
        } else {
          const if_else* ie = any_cast<const if_else*>(s);
          initStmt(p, v ? ie->VpiStmt() : ie->VpiElseStmt(), budget);
        }
        return;
      }
      case uhdmfor_stmt: {
        const for_stmt* f = any_cast<const for_stmt*>(s);
        const any* var = nullptr;
        const any* from = nullptr;
        if (f->VpiForInitStmts() && f->VpiForInitStmts()->size() == 1)
          if (const assignment* a =
                  any_cast<const assignment*>(f->VpiForInitStmts()->front())) {
            var = a->Lhs();
            from = a->Rhs();
          }
        if (var == nullptr || from == nullptr)
          refuse(f, "loop of no single initialization");
        if (const any* a = nullptr; isRef(var, &a)) {
          if (a == nullptr) a = varByName(m_module, nullptr, var->VpiName());
          if (a == nullptr || !m_loopOnly.count(a))
            refuse(f, "loop over a variable read or written out of its loops");
          var = a;
        }
        if (intTs(var) == nullptr)
          refuse(f, "loop over a variable that is not an int or an integer");
        if (m_loopVars.count(var))
          refuse(f, "loop over the variable of a loop around it");
        const any* inc = f->VpiForIncStmts() && f->VpiForIncStmts()->size() == 1
                             ? f->VpiForIncStmts()->front()
                             : nullptr;
        const Head h = loopHead(f, var, from, f->VpiCondition(), inc);
        int64_t i = 0, b = 0;
        if (!constEval(from, i) || !constEval(h.bound, b))
          refuse(f, "initial loop of bounds that are not constant");
        const std::string k = "sv_init" + std::to_string(++m_loopCount);
        const std::string raw(var->VpiName());
        m_loopVars[var] = k;
        m_loopVarByName[raw] = k;
        auto more = [&] {
          switch (h.op) {
            case vpiLtOp:
              return i < b;
            case vpiLeOp:
              return i <= b;
            case vpiGtOp:
              return i > b;
            default:
              return i >= b;
          }
        };
        try {
          for (; more(); i += h.step) {
            m_loopBind[k] = i;
            initStmt(p, f->VpiStmt(), budget);
          }
        } catch (...) {
          m_loopVars.erase(var);
          m_loopVarByName.erase(raw);
          m_loopBind.erase(k);
          throw;
        }
        m_loopVars.erase(var);
        m_loopVarByName.erase(raw);
        m_loopBind.erase(k);
        return;
      }
      case uhdmevent_control:
      case uhdmdelay_control:
      case uhdmwait_stmt:
      case uhdmwait_fork:
      case uhdmevent_stmt:
        refuse(s, "initial process with a delay or an event control");
      case uhdmsys_func_call:
        refuse(s, "initial process with a system task: " +
                      std::string(s->VpiName()));
      default:
        refuse(s, "initial process statement " + UhdmName(s->UhdmType()));
    }
  }

  void initAssign(const process_stmt* p, const assignment* a) {
    const any* lhs = a->Lhs();
    const any* rhs = a->Rhs();
    // A value of constants: none of the module's signals, nor one this
    // process set.
    if (readsObject(rhs)) refuse(rhs, "initial value that reads a signal");
    const any* idx = nullptr;
    std::string_view name = lhs->VpiName();
    if (const bit_select* bs = any_cast<const bit_select*>(lhs))
      idx = bs->VpiIndex();
    else if (lhs->UhdmType() != uhdmref_obj)
      refuse(lhs, "initial assignment to a part of a signal");
    const any* decl = nullptr;
    const typespec* ts = declTs(lhs, name, &decl);
    if (m_module->Ports())
      for (const port* pt : *m_module->Ports())
        if (pt->VpiName() == name && pt->VpiDirection() != vpiOutput)
          refuse(lhs, "initial value of a port that is not an output");
    const array_typespec* at = any_cast<const array_typespec*>(ts);
    if ((idx != nullptr) != (at != nullptr))
      refuse(lhs, "initial assignment to a part of a signal");
    const typespec* ets = at ? actualTs(at->Elem_typespec()) : ts;
    const int64_t n = ets ? widthOf(ets) : 1;
    std::string bits;
    if (!typedBits(rhs, ets, n, bits))
      refuse(rhs, "initial value that is not a constant of 0 and 1 bits");
    Init& in = m_inits[std::string(name)];
    if (in.by && in.by != p)
      refuse(lhs, "object that two initial processes write");
    in.by = p;
    in.n = n;
    if (idx) {
      int64_t k = 0;
      if (!constEval(idx, k))
        refuse(lhs, "initial element index that is not constant");
      in.elems[k] = bits;
    } else {
      in.bits = bits;
    }
  }

  // The initial processes of m: their values in m_inits, the processes in
  // m_initDone.  An object one sets is written by no other process but a
  // clocked one (which does not run at time 0) and no continuous
  // assignment: its value at time 0 is the one of its declaration.
  // Whether a refusal of the constant form is of a system task that the
  // process form translates.
  static bool displayTask(const std::string& what) {
    static const std::string_view pre = "initial process with a system task: ";
    if (what.rfind(pre, 0) != 0) return false;
    static const std::set<std::string, std::less<>> tasks = {
        "$display", "$displayb", "$displayo", "$displayh", "$write", "$writeb",
        "$writeo",  "$writeh",   "$info",     "$warning",  "$error", "$fatal"};
    return tasks.count(std::string_view(what).substr(pre.size())) != 0;
  }

  void initials(const module_inst* m) {
    m_inits.clear();
    m_initDone.clear();
    m_initProcs.clear();
    if (m->Process() == nullptr) return;
    bool anyInitial = false;
    for (const process_stmt* p : *m->Process())
      anyInitial = anyInitial || any_cast<const initial*>(p) != nullptr;
    if (!anyInitial) return;
    if (!m_paramValues.empty() && !paramsAtDefaults())
      for (const process_stmt* p : *m->Process())
        if (any_cast<const initial*>(p))
          refuse(p,
                 "initial process in a module whose instances override its "
                 "parameters");
    for (const process_stmt* p : *m->Process()) {
      const initial* in = any_cast<const initial*>(p);
      if (in == nullptr) continue;
      int budget = 1 << 16;
      try {
        initStmt(p, in->Stmt(), budget);
        m_initDone.insert(p);
      } catch (const Refusal& r) {
        // What a process does but the declarations' values cannot hold: a
        // process run once (initialText).
        if (r.what != "initial value that reads a signal" &&
            r.what != "initial process that declares a variable" &&
            !displayTask(r.what))
          throw;
        for (auto it = m_inits.begin(); it != m_inits.end();)
          it = it->second.by == p ? m_inits.erase(it) : std::next(it);
        m_initProcs.insert(p);
      }
    }
    if (m_inits.empty()) return;
    std::set<std::string> others;
    for (const process_stmt* p : *m->Process()) {
      const always* al = any_cast<const always*>(p);
      if (al == nullptr) continue;
      const any* b = al->Stmt();
      bool clocked = al->VpiAlwaysType() == vpiAlwaysFF;
      if (const event_control* ec = any_cast<const event_control*>(b)) {
        if (const operation* o = any_cast<const operation*>(ec->VpiCondition()))
          if (o->VpiOpType() == vpiPosedgeOp ||
              o->VpiOpType() == vpiNegedgeOp || o->VpiOpType() == vpiListOp ||
              o->VpiOpType() == vpiEventOrOp)
            clocked = clocked || edgeOnly(o);
        b = ec->Stmt();
      }
      if (clocked) continue;
      std::set<const any*> w;
      written(b, w);
      for (const any* x : w) others.insert(std::string(x->VpiName()));
    }
    if (m->Cont_assigns())
      for (const cont_assign* ca : *m->Cont_assigns())
        if (const any* x = writtenObj(ca->Lhs()))
          others.insert(std::string(x->VpiName()));
    for (const auto& [n, in] : m_inits)
      if (others.count(n))
        refuse(in.by,
               "object that an initial process and a process that is not "
               "clocked or a continuous assignment write: " +
                   n);
  }

  // Whether an expression reads an object: not only constants,
  // parameters, enumeration constants and loop variables.
  bool readsObject(const any* e) const {
    if (e == nullptr || any_cast<const constant*>(e)) return false;
    if (paramOf(e) || enumOf(e) || loopVarOf(e)) return false;
    if (const operation* o = any_cast<const operation*>(e)) {
      if (o->Operands())
        for (const any* a : *o->Operands())
          if (readsObject(a)) return true;
      return false;
    }
    if (const tagged_pattern* t = any_cast<const tagged_pattern*>(e))
      return readsObject(t->Pattern());
    if (const sys_func_call* f = any_cast<const sys_func_call*>(e)) {
      if (f->VpiName() != "$clog2") return true;
      if (f->Tf_call_args())
        for (const any* a : *f->Tf_call_args())
          if (readsObject(a)) return true;
      return false;
    }
    return true;
  }

  // Whether an event expression is of edges only.
  static bool edgeOnly(const operation* o) {
    if (o->VpiOpType() == vpiPosedgeOp || o->VpiOpType() == vpiNegedgeOp)
      return true;
    if (o->Operands())
      for (const any* a : *o->Operands()) {
        const operation* x = any_cast<const operation*>(a);
        if (x == nullptr || !edgeOnly(x)) return false;
      }
    return o->Operands() && !o->Operands()->empty();
  }

  // The VHDL initial value of an object an initial process sets, from its
  // bits ('?': X, or 0 of a two-state type).
  std::string initValue(const Init& in, const typespec* ets, bool scalar,
                        const array_typespec* at) {
    const char unset = twoState(ets) ? '0' : 'X';
    auto lit = [&](std::string b) {
      if (b.empty()) b = std::string(in.n, '?');
      for (char& c : b)
        if (c == '?') c = unset;
      return bitsLiteral(b, scalar);
    };
    if (at == nullptr) return lit(in.bits);
    std::string r;
    for (const auto& [k, b] : in.elems)
      r += (r.empty() ? "" : ", ") + std::to_string(k) + " => " + lit(b);
    // Of every element, no `others`.
    if (at->Ranges() && at->Ranges()->size() == 1) {
      int64_t l = 0, h = 0;
      const range* rg = at->Ranges()->front();
      if (constEval(rg->Left_expr(), l) && constEval(rg->Right_expr(), h) &&
          static_cast<int64_t>(in.elems.size()) == std::abs(l - h) + 1 &&
          in.elems.begin()->first == std::min(l, h) &&
          in.elems.rbegin()->first == std::max(l, h))
        return "(" + r + ")";
    }
    const std::string dflt = scalar
                                 ? std::string("'") + unset + "'"
                                 : std::string("(others => '") + unset + "')";
    return "(" + r + ", others => " + dflt + ")";
  }

  // ------------------------------------------- writers of disjoint bits

  // The bits a writer writes of an object: some static ranges [hi:lo] of
  // its vector, or the whole of it.
  struct Bits {
    bool whole = false;
    std::vector<std::pair<int64_t, int64_t>> iv;  // (hi, lo)
  };

  // The static bits [hi:lo] an assignment target writes: a member of a
  // packed structure or union, a constant select of a vector [n:0].
  bool lhsBits(const any* lhs, int64_t& hi, int64_t& lo) {
    try {
      if (any_cast<const hier_path*>(lhs)) {
        const Member mm = member(lhs);
        if (mm.whole || mm.idx) return false;
        hi = mm.hi;
        lo = mm.lo;
        return true;
      }
      const Obj* o = nullptr;
      if (lhs->UhdmType() == uhdmbit_select ||
          lhs->UhdmType() == uhdmpart_select)
        o = &refObj(lhs);
      if (o == nullptr || o->isArray) return false;
      int64_t l = 0, r = 0;
      if (!vecBounds(o->ts, l, r) || r != 0 || l < r) return false;
      if (const bit_select* bs = any_cast<const bit_select*>(lhs)) {
        int64_t k = 0;
        if (!intOnly(bs->VpiIndex()) || readsModuleParam(bs->VpiIndex()) ||
            !constEval(bs->VpiIndex(), k) || k < 0 || k > l)
          return false;
        hi = lo = k;
        return true;
      }
      const part_select* ps = any_cast<const part_select*>(lhs);
      int64_t a = 0, b = 0;
      if (!intOnly(ps->Left_range()) || !intOnly(ps->Right_range()) ||
          readsModuleParam(ps->Left_range()) ||
          readsModuleParam(ps->Right_range()) ||
          !constEval(ps->Left_range(), a) || !constEval(ps->Right_range(), b) ||
          a < b || b < 0 || a > l)
        return false;
      hi = a;
      lo = b;
      return true;
    } catch (const Refusal&) {
      return false;
    }
  }

  void addBits(std::map<const any*, Bits>& w, const any* lhs) {
    const any* x = writtenObj(lhs);
    if (x == nullptr) return;
    Bits& b = w[x];
    int64_t hi = 0, lo = 0;
    if (lhsBits(lhs, hi, lo))
      b.iv.emplace_back(hi, lo);
    else
      b.whole = true;
  }

  // The bits of the objects a statement writes (as written() does).
  void writtenBits(const any* s, std::map<const any*, Bits>& w) {
    if (s == nullptr) return;
    switch (s->UhdmType()) {
      case uhdmassignment:
        addBits(w, any_cast<const assignment*>(s)->Lhs());
        return;
      case uhdmbegin:
        if (const auto* v = any_cast<const begin*>(s)->Stmts())
          for (const any* x : *v) writtenBits(x, w);
        return;
      case uhdmnamed_begin:
        if (const auto* v = any_cast<const named_begin*>(s)->Stmts())
          for (const any* x : *v) writtenBits(x, w);
        return;
      case uhdmif_stmt:
        writtenBits(any_cast<const if_stmt*>(s)->VpiStmt(), w);
        return;
      case uhdmif_else:
        writtenBits(any_cast<const if_else*>(s)->VpiStmt(), w);
        writtenBits(any_cast<const if_else*>(s)->VpiElseStmt(), w);
        return;
      case uhdmcase_stmt:
        if (const auto* v = any_cast<const case_stmt*>(s)->Case_items())
          for (const case_item* ci : *v) writtenBits(ci->Stmt(), w);
        return;
      case uhdmfor_stmt:
        writtenBits(any_cast<const for_stmt*>(s)->VpiStmt(), w);
        return;
      default: {
        // A call: of what it writes, all.
        std::set<const any*> all;
        written(s, all);
        for (const any* x : all) w[x].whole = true;
        return;
      }
    }
  }

  static const any* processBody(const process_stmt* p) {
    const always* al = any_cast<const always*>(p);
    if (al == nullptr) return nullptr;
    const any* b = al->Stmt();
    if (const event_control* ec = any_cast<const event_control*>(b))
      b = ec->Stmt();
    return b;
  }

  // The objects that the module's continuous assignments and processes
  // write in disjoint static bits, each writer its own: the processes of
  // them write only their bits back (a VHDL driver of a static slice
  // drives only its bits; a dynamic one, all of the signal).  Not one an
  // instance's port connects to.
  void planShared(const module_inst* m) {
    m_shared.clear();
    m_unshared.clear();
    m_writerCount.clear();
    std::map<const any*, std::vector<Bits>> ws;
    if (m->Cont_assigns())
      for (const cont_assign* ca : *m->Cont_assigns()) {
        std::map<const any*, Bits> w;
        addBits(w, ca->Lhs());
        for (const auto& [x, b] : w) ws[x].push_back(b);
      }
    if (m->Process())
      for (const process_stmt* p : *m->Process()) {
        if (m_initDone.count(p)) continue;
        std::map<const any*, Bits> w;
        writtenBits(processBody(p), w);
        for (const auto& [x, b] : w) ws[x].push_back(b);
      }
    std::set<std::string> connected;
    for (const ref_module* rm : allRefs(m))
      if (rm->Ports())
        for (const port* pt : *rm->Ports()) {
          std::set<std::string> rd;
          reads(pt->High_conn(), rd);
          connected.insert(rd.begin(), rd.end());
        }
    for (const auto& [x, v] : ws) {
      m_writerCount[x] = static_cast<int>(v.size());
      if (v.size() < 2) continue;
      const Obj* o = objOf(x);
      if (o == nullptr || connected.count(o->name)) continue;
      bool whole = false, slices = false, overlap = false;
      for (const Bits& b : v) {
        whole = whole || b.whole;
        slices = slices || !b.iv.empty();
      }
      // Of one writer, its ranges may overlap; of two, not.
      for (size_t i = 0; i < v.size(); i++)
        for (size_t j = i + 1; j < v.size(); j++)
          for (const auto& [h1, l1] : v[i].iv)
            for (const auto& [h2, l2] : v[j].iv)
              if (l1 <= h2 && l2 <= h1) overlap = true;
      if (!slices) continue;  // of whole writes: the refusal of before
      if (whole)
        m_unshared[x] =
            "signal of several writers, one of them of bits that are not "
            "static (all of it, or a select of a dynamic index): " +
            o->name;
      else if (overlap)
        m_unshared[x] = "signal of two writers of the same bits: " + o->name;
      else
        m_shared.insert(x);
    }
  }

  // The write back of a comb process's variable `v` to the signal `n` it
  // shares with other writers: of each bit range the process writes.
  std::string sharedWriteBack(const any* p, const any* x, const std::string& n,
                              const std::string& v) {
    std::map<const any*, Bits> w;
    writtenBits(p, w);
    std::set<std::pair<int64_t, int64_t>> rs(w[x].iv.begin(), w[x].iv.end());
    // Merged: overlapping or adjacent ranges, one slice.
    std::vector<std::pair<int64_t, int64_t>> lohi;
    lohi.reserve(rs.size());
    for (const auto& [h, l] : rs) lohi.emplace_back(l, h);
    std::sort(lohi.begin(), lohi.end());
    std::vector<std::pair<int64_t, int64_t>> mg;
    for (const auto& [l, h] : lohi)
      if (!mg.empty() && l <= mg.back().second + 1)
        mg.back().second = std::max(mg.back().second, h);
      else
        mg.emplace_back(l, h);
    std::string r;
    for (auto it = mg.rbegin(); it != mg.rend(); ++it) {
      const std::string sl = it->first == it->second
                                 ? "(" + std::to_string(it->first) + ")"
                                 : "(" + std::to_string(it->second) +
                                       " downto " + std::to_string(it->first) +
                                       ")";
      r.append("    ")
          .append(n)
          .append(sl)
          .append(" <= ")
          .append(v)
          .append(sl)
          .append(";\n");
    }
    return r;
  }

  std::string driverProcess(const process_stmt* p,
                            std::map<const any*, int>& drivers) {
    if (m_initDone.count(p)) return "";  // in the declarations' values
    std::set<const any*> w;
    if (const always* al = any_cast<const always*>(p)) {
      const any* b = al->Stmt();
      if (const event_control* ec = any_cast<const event_control*>(b))
        b = ec->Stmt();
      written(b, w);
    }
    if (const initial* in = any_cast<const initial*>(p)) written(in->Stmt(), w);
    for (const any* x : w)
      if (drivers[x]++ && !m_shared.count(x)) {
        if (const auto u = m_unshared.find(x); u != m_unshared.end())
          refuse(p, u->second);
        refuse(p,
               "signal written by two processes or by a process and "
               "a continuous assignment");
      }
    return process(p);
  }

  // Concurrent statements written at depth 1, moved to depth d.
  static std::string indented(const std::string& t, int d) {
    if (d <= 1) return t;
    const std::string pad(2 * (d - 1), ' ');
    std::string r;
    size_t i = 0;
    while (i < t.size()) {
      const size_t e = t.find('\n', i);
      const size_t n = e == std::string::npos ? t.size() : e + 1;
      if (n > i + 1) r += pad;
      r += t.substr(i, n - i);
      i = n;
    }
    return r;
  }

  // The label of a generate block: its name, else one of ours.
  std::string genLabel(const any* blk, int depth,
                       std::set<std::string>& names) {
    std::string raw;
    if (const named_begin* nb = any_cast<const named_begin*>(blk))
      raw = std::string(nb->VpiName());
    if (raw.empty())
      m_genUnnamed[depth]++;
    else
      m_genNamed[depth].insert(raw);
    if (raw.empty()) {
      do raw = "sv_gen" + std::to_string(++m_genCount);
      while (names.count(lower(raw)));
    }
    if (!names.insert(lower(raw)).second)
      refuse(blk, "generate block of a name declared twice: " + raw);
    return vname(raw);
  }

  // The generate blocks of the elaborated instances that the definition
  // holds: a block it lost would be lost by the translation (the
  // definition drops a loop of a generate region).  The blocks of the
  // instances' scopes are named, `genblkN` if unnamed; a branch not taken
  // and a loop of no iteration have none.
  void checkGenScopes(const module_inst* def) {
    const auto it = m_elabByDef.find(std::string(def->VpiDefName()));
    if (it == m_elabByDef.end()) return;
    for (const module_inst* m : it->second) {
      // The blocks by depth, from their full names: `top.g[0].h[1]` is h at
      // depth 2.
      const std::string prefix = std::string(m->VpiFullName()) + ".";
      std::map<int, std::set<std::string>> named, unnamed;
      std::function<void(const VectorOfgen_scope_array*)> walk =
          [&](const VectorOfgen_scope_array* v) {
            if (v == nullptr) return;
            for (const gen_scope_array* g : *v) {
              std::string fn(g->VpiFullName());
              if (fn.rfind(prefix, 0) == 0) fn = fn.substr(prefix.size());
              int depth = 1;
              std::string last;
              size_t b = 0;
              for (size_t e = 0; e <= fn.size(); e++)
                if (e == fn.size() || fn[e] == '.') {
                  last = fn.substr(b, e - b);
                  if (e < fn.size()) depth++;
                  b = e + 1;
                }
              if (const size_t k = last.find('['); k != std::string::npos)
                last.resize(k);
              (last.rfind("genblk", 0) == 0 ? unnamed : named)[depth].insert(
                  last);
              if (g->Gen_scopes())
                for (const gen_scope* sc : *g->Gen_scopes())
                  walk(sc->Gen_scope_arrays());
            }
          };
      walk(m->Gen_scope_arrays());
      for (const auto& [depth, ns] : named)
        for (const std::string& n : ns)
          if (!m_genNamed[depth].count(n))
            refuse(def, "generate block the definition does not hold: " + n);
      for (const auto& [depth, ns] : unnamed)
        if (static_cast<int>(ns.size()) > m_genUnnamed[depth])
          refuse(def, "unnamed generate block the definition does not hold");
    }
  }

  // A generate statement at depth d: a VHDL generate statement.
  std::string genStmt(const any* g, int d, std::map<const any*, int>& drivers,
                      bool inFor, std::set<std::string>& names) {
    switch (g->UhdmType()) {
      case uhdmgen_for:
        return genFor(any_cast<const gen_for*>(g), d, drivers, names);
      case uhdmgen_if: {
        const gen_if* gi = any_cast<const gen_if*>(g);
        return genIf(gi, gi->VpiCondition(), gi->VpiStmt(), nullptr, "", d,
                     drivers, inFor, names);
      }
      case uhdmgen_if_else: {
        const gen_if_else* gi = any_cast<const gen_if_else*>(g);
        return genIf(gi, gi->VpiCondition(), gi->VpiStmt(), gi->VpiElseStmt(),
                     "", d, drivers, inFor, names);
      }
      default:
        refuse(g, "generate statement " + std::string(UhdmName(g->UhdmType())));
    }
  }

  // The truth of a generate condition, a static VHDL boolean: of
  // integers, VHDL's own relations and logical operators.
  std::string genCond(const any* c) {
    std::set<std::string> rd;
    reads(c, rd);
    if (!rd.empty()) refuse(c, "generate condition that reads a signal");
    return intCond(c);
  }

  std::string intCond(const any* c) {
    if (intOnly(c)) return "(" + intex(c) + " /= 0)";
    const operation* o = any_cast<const operation*>(c);
    if (o == nullptr || o->Operands() == nullptr) return cond(c);
    const auto& ops = *o->Operands();
    auto rel = [&](const char* op) {
      if (ops.size() != 2 || !intOnly(ops[0]) || !intOnly(ops[1]))
        return cond(c);
      return "(" + intex(ops[0]) + " " + op + " " + intex(ops[1]) + ")";
    };
    switch (o->VpiOpType()) {
      case vpiNotOp:
        if (ops.size() == 1) return "(not " + intCond(ops[0]) + ")";
        break;
      case vpiLogAndOp:
        if (ops.size() == 2)
          return "(" + intCond(ops[0]) + " and " + intCond(ops[1]) + ")";
        break;
      case vpiLogOrOp:
        if (ops.size() == 2)
          return "(" + intCond(ops[0]) + " or " + intCond(ops[1]) + ")";
        break;
      case vpiLtOp:
        return rel("<");
      case vpiLeOp:
        return rel("<=");
      case vpiGtOp:
        return rel(">");
      case vpiGeOp:
        return rel(">=");
      case vpiEqOp:
        return rel("=");
      case vpiNeqOp:
        return rel("/=");
      default:
        break;
    }
    return cond(c);
  }

  // `if (c) A else B` (B possibly another if): `if c generate A`, then
  // B under `not c` (VHDL-2008's else generate is left to readers that
  // lack it).  `prior` is the conjunction of the earlier branches' "not".
  std::string genIf(const any* at, const any* c, const any* thenB,
                    const any* elseB, const std::string& prior, int d,
                    std::map<const any*, int>& drivers, bool inFor,
                    std::set<std::string>& names) {
    if (c == nullptr) refuse(at, "generate if of no condition");
    const std::string cv = genCond(c);
    const std::string here = prior.empty() ? cv : prior + " and " + cv;
    const std::string notHere =
        (prior.empty() ? std::string() : prior + " and ") + "not " + cv;
    std::string out;
    // The branches exclude each other: a signal each writes has one
    // driver.
    const std::map<const any*, int> before = drivers;
    std::map<const any*, int> merged = drivers;
    auto mergeIn = [&]() {
      for (const auto& [k, n] : drivers) merged[k] = std::max(merged[k], n);
      drivers = before;
    };
    // The conditions of the branch around: of an instance in it, its
    // elaborated instances are those where they hold.
    struct Cond {
      std::vector<std::pair<const any*, bool>>& v;
      Cond(std::vector<std::pair<const any*, bool>>& v, const any* c, bool p)
          : v(v) {
        v.emplace_back(c, p);
      }
      ~Cond() { v.pop_back(); }
      Cond(const Cond&) = delete;
      Cond& operator=(const Cond&) = delete;
    };
    if (thenB) {
      const Cond on(m_genConds, c, true);
      out += genBranch(thenB, "if " + here, d, drivers, inFor, names);
      mergeIn();
    }
    if (elseB) {
      const Cond off(m_genConds, c, false);
      // `else if`: the definition wraps the if in an unnamed begin, as it
      // does `else begin if ... end`, both a block of no scope in the
      // elaborated model.
      if (const begin* b = any_cast<const begin*>(elseB);
          b != nullptr && b->Stmts() != nullptr && b->Stmts()->size() == 1 &&
          (b->Stmts()->front()->UhdmType() == uhdmgen_if ||
           b->Stmts()->front()->UhdmType() == uhdmgen_if_else))
        elseB = b->Stmts()->front();
      if (const gen_if* gi = any_cast<const gen_if*>(elseB)) {
        out += genIf(gi, gi->VpiCondition(), gi->VpiStmt(), nullptr, notHere, d,
                     drivers, inFor, names);
      } else if (const gen_if_else* ge = any_cast<const gen_if_else*>(elseB)) {
        out += genIf(ge, ge->VpiCondition(), ge->VpiStmt(), ge->VpiElseStmt(),
                     notHere, d, drivers, inFor, names);
      } else {
        out += genBranch(elseB, "if " + notHere, d, drivers, inFor, names);
      }
      mergeIn();
    }
    drivers = merged;
    return out;
  }

  struct Hoist {
    const any* at = nullptr;  // a reference
    std::string name;         // the architecture's signal
    std::string type;         // of an element; empty until declared
    Shape sh;
    const typespec* ts = nullptr;
    size_t loops = 0;
  };

  // A VHDL basic identifier: letters, digits and single underscores, of
  // no underscore at its end.
  static bool plainName(const std::string& n) {
    if (n.empty() || n.back() == '_' || n.find("__") != std::string::npos)
      return false;
    return std::all_of(n.begin(), n.end(), [](char c) {
      return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
    });
  }

  // A path `u.n` in a module, of an instance u and an object n of its
  // module that is not a port: the module's object, or null.
  const any* xmrTarget(const module_inst* m, const hier_path* h,
                       const module_inst** child = nullptr) const {
    const VectorOfany* el = h->Path_elems();
    if (m == nullptr || m->Ref_modules() == nullptr || el == nullptr ||
        el->size() != 2 || el->front()->UhdmType() != uhdmref_obj ||
        el->back()->UhdmType() != uhdmref_obj)
      return nullptr;
    const std::string u(el->front()->VpiName()), n(el->back()->VpiName());
    for (const ref_module* rm : *m->Ref_modules()) {
      if (rm->VpiName() != u) continue;
      const module_inst* cd = defOf(rm->VpiDefName());
      if (cd == nullptr || cd->VpiLanguage() == vpiVhdlLanguage) return nullptr;
      if (cd->Ports())
        for (const port* p : *cd->Ports())
          if (p->VpiName() == n) return nullptr;
      if (child) *child = cd;
      if (cd->Nets())
        for (const nets* x : *cd->Nets())
          if (x->VpiName() == n) return x;
      if (cd->Variables())
        for (const variables* x : *cd->Variables())
          if (x->VpiName() == n) return x;
      return nullptr;
    }
    return nullptr;
  }

  // Whether an output port of a net of the wire type may be driven by
  // nothing: no hierarchical path of the design ends in its name, and the
  // module has no generate block (zDriven then looks at its statements).  Such
  // a net is Z (IEEE 1800-2023 6.6.1), and so is its VHDL port.
  bool undrivenNet(const module_inst* m, const port* p) {
    const std::string name(p->VpiName());
    const logic_net* ln =
        any_cast<const logic_net*>(varByName(m, nullptr, name));
    if (ln == nullptr) return false;
    const int nt = ln->VpiNetType();
    if (nt != 0 && nt != vpiWire && nt != vpiTri && nt != vpiUwire)
      return false;
    if ((m->Gen_scope_arrays() && !m->Gen_scope_arrays()->empty()) ||
        (m->Gen_stmts() && !m->Gen_stmts()->empty()))
      return false;
    if (!m_pathTailsDone) {
      m_pathTailsDone = true;
      class Tails : public UhdmListener {
       public:
        explicit Tails(std::set<std::string>* out) : m_out(out) {}
        void enterHier_path(const hier_path* h) final {
          if (h->Path_elems() && !h->Path_elems()->empty())
            m_out->insert(std::string(h->Path_elems()->back()->VpiName()));
        }

       private:
        std::set<std::string>* m_out;
      } tails(&m_pathTails);
      if (m_design->AllModules())
        for (const module_inst* x : *m_design->AllModules()) tails.listenAny(x);
    }
    if (m_pathTails.count(name)) return false;
    return true;
  }

  // An output port undrivenNet may give Z: its default is a mark in the
  // port text until the module's drivers are known (zPorts).
  struct ZPort {
    std::string mark;
    std::string name;
    bool bit;
  };
  // Whether a ZPort is driven: by a writer of the module's statements or
  // an instance connection that names it.
  bool zDriven(const module_inst* m, const ZPort& z,
               const std::map<const any*, int>& drivers) {
    for (const auto& [x, n] : drivers)
      if (n > 0 && x != nullptr && x->VpiName() == z.name) return true;
    std::set<std::string> rd;
    for (const ref_module* rm : allRefs(m))
      if (rm->Ports())
        for (const port* pt : *rm->Ports()) reads(pt->High_conn(), rd);
    const auto o = m_objByName.find(z.name);
    return rd.count(z.name) != 0 ||
           (o != m_objByName.end() && rd.count(o->second.name) != 0);
  }

  // The objects that each module reads by a path through an instance
  // (m_xmrs): of a bit or vector type of no parameter, read and not
  // written.
  void prepareXmrs() {
    if (m_xmrsDone) return;
    m_xmrsDone = true;
    if (m_design->AllModules() == nullptr) return;
    struct Scan : public UhdmListener {
      std::vector<const hier_path*> found;
      std::set<const any*> lhs;
      void enterAssignment(const assignment* a) final { lhs.insert(a->Lhs()); }
      void enterCont_assign(const cont_assign* a) final {
        lhs.insert(a->Lhs());
      }
      void enterHier_path(const hier_path* h) final { found.push_back(h); }
    };
    for (const module_inst* m : *m_design->AllModules()) {
      Scan scan;
      if (m->Cont_assigns())
        for (const cont_assign* ca : *m->Cont_assigns()) scan.listenAny(ca);
      if (m->Process())
        for (const process_stmt* ps : *m->Process()) scan.listenAny(ps);
      for (const hier_path* h : scan.found) {
        if (scan.lhs.count(h)) continue;
        const module_inst* cd = nullptr;
        const any* x = xmrTarget(m, h, &cd);
        if (x == nullptr) continue;
        const ref_typespec* rt = nullptr;
        if (const nets* n = any_cast<const nets*>(x)) rt = n->Typespec();
        if (const variables* v = any_cast<const variables*>(x))
          rt = v->Typespec();
        const typespec* ts = actualTs(rt);
        if (ts && (any_cast<const logic_typespec*>(ts) == nullptr ||
                   !literalType(ts) || tsSigned(ts)))
          continue;
        m_xmrs[std::string(cd->VpiDefName())][std::string(x->VpiName())] = ts;
      }
    }
  }

  // A read of `u.n`, an object of an instance that is not a port: the
  // module's signal `u_n` of the entity's port `sv_xmr_n`; null for
  // another path.  A write, or an object that is not of bits of a literal
  // type, is refused.
  const Obj* xmrObj(const any* e, bool write) {
    const hier_path* h = any_cast<const hier_path*>(e);
    const module_inst* cd = nullptr;
    if (h == nullptr || xmrTarget(m_module, h, &cd) == nullptr) return nullptr;
    const std::string path(e->VpiName());
    if (write)
      refuse(e, "assignment to an object of an instance by its path: " + path);
    if (!m_genPath.empty())
      refuse(e,
             "reference to an object of an instance by its path from a "
             "generate block: " +
                 path);
    const auto d = m_xmrs.find(std::string(cd->VpiDefName()));
    const std::string n(h->Path_elems()->back()->VpiName());
    const auto x =
        d == m_xmrs.end() ? decltype(d->second.end())() : d->second.find(n);
    if (d == m_xmrs.end() || x == d->second.end())
      refuse(e,
             "reference to an object of an instance by its path that is "
             "not of bits of a type of no parameter: " +
                 path);
    if (const auto it = m_objs.find(e); it != m_objs.end()) return &it->second;
    const std::string u(h->Path_elems()->front()->VpiName());
    auto& used = m_xmrUsed[u];
    std::string sig;
    if (const auto it = used.find(n); it != used.end()) {
      sig = it->second;
    } else {
      sig = "sv_x_" + u + "_" + n;
      if (!plainName(sig))
        refuse(e,
               "object of an instance read by its path whose VHDL name "
               "would not be an identifier: " +
                   sig);
      used[n] = sig;
      Shape sh;
      sh.width = "1";
      const std::string t =
          x->second ? vhdlType(x->second, e, sh, sig) : "std_logic";
      m_hoistDecls += "  signal " + sig + " : " + t + ";\n";
      m_types[sig] = t;
    }
    Obj ob;
    ob.name = sig;
    ob.ts = x->second;
    ob.sgn = false;
    ob.sh.width = "1";
    if (x->second) vhdlType(x->second, e, ob.sh, sig);
    if (ob.sh.k == Shape::Vec) {
      int64_t l = 0, r = 0;
      vecBounds(x->second, l, r);
      m_widths[sig] = (l > r ? l - r : r - l) + 1;
      m_downto[sig] = l >= r;
      m_bounds[sig] = {std::min(l, r), std::max(l, r)};
      ob.dims = pdims(x->second, e);
    } else {
      m_widths[sig] = 1;
    }
    m_objs[e] = ob;
    return &m_objs[e];
  }

  // The nets of generate blocks that the module's own statements name by
  // their path, `gb[1].x`, `nb.sub.y`: each an array signal of the
  // architecture, of a dimension per loop of the path (m_genHoist).
  void genHoists(const module_inst* m, const std::set<std::string>& names) {
    struct Scan : public UhdmListener {
      std::vector<const hier_path*> found;
      void enterHier_path(const hier_path* h) final { found.push_back(h); }
    } scan;
    if (m->Cont_assigns())
      for (const cont_assign* ca : *m->Cont_assigns()) scan.listenAny(ca);
    if (m->Process())
      for (const process_stmt* ps : *m->Process()) scan.listenAny(ps);
    for (const hier_path* h : scan.found) {
      std::string key;
      size_t loops = 0;
      if (!genPathOf(m, h, key, loops)) continue;
      Hoist& x = m_genHoist[key];
      if (x.at) continue;
      x.at = h;
      x.loops = loops;
      std::string n = "sv_g";
      for (char c : ("." + key)) n += c == '.' ? '_' : c;
      if (!plainName(n))
        refuse(h,
               "net of a generate block named by its path whose VHDL "
               "name would not be an identifier: " +
                   n);
      const std::string base = n;
      for (int k = 2; names.count(lower(n)) || m_objByName.count(n); k++)
        n = base + "_v" + std::to_string(k);
      x.name = n;
    }
  }

  // The block names of a path from the module (`gb[1].x`: "gb.x"), its
  // loops; false if its first element names no generate block of the
  // module.  A block of no name, or an element that is not a block, is
  // refused.
  bool genPathOf(const module_inst* m, const hier_path* h, std::string& key,
                 size_t& loops) const {
    const VectorOfany* el = h->Path_elems();
    if (m->Gen_stmts() == nullptr || el == nullptr || el->size() < 2)
      return false;
    // The blocks of a list of generate statements, by name: whether a
    // loop, and their items.
    auto blocks =
        [](const any* x,
           std::vector<std::tuple<std::string, bool, const any*>>& out) {
          std::function<void(const any*)> add = [&](const any* g) {
            if (const gen_for* f = any_cast<const gen_for*>(g)) {
              out.emplace_back(genRaw(f->VpiStmt()), true, f->VpiStmt());
            } else if (const gen_if_else* ie =
                           any_cast<const gen_if_else*>(g)) {
              out.emplace_back(genRaw(ie->VpiStmt()), false, ie->VpiStmt());
              if (any_cast<const gen_if*>(ie->VpiElseStmt()) ||
                  any_cast<const gen_if_else*>(ie->VpiElseStmt()))
                add(ie->VpiElseStmt());
              else
                out.emplace_back(genRaw(ie->VpiElseStmt()), false,
                                 ie->VpiElseStmt());
            } else if (const gen_if* gi = any_cast<const gen_if*>(g)) {
              out.emplace_back(genRaw(gi->VpiStmt()), false, gi->VpiStmt());
            } else if (const gen_region* r = any_cast<const gen_region*>(g)) {
              // `generate ... endgenerate`: its items in place.
              const VectorOfany* st = nullptr;
              if (const begin* b = any_cast<const begin*>(r->VpiStmt()))
                st = b->Stmts();
              else if (const named_begin* nb =
                           any_cast<const named_begin*>(r->VpiStmt()))
                st = nb->Stmts();
              if (st)
                for (const any* y : *st) add(y);
            }
          };
          add(x);
        };
    std::vector<std::tuple<std::string, bool, const any*>> level;
    for (const any* g : *m->Gen_stmts()) blocks(g, level);
    for (size_t i = 0; i + 1 < el->size(); i++) {
      const any* x = (*el)[i];
      const bool indexed = x->UhdmType() == uhdmbit_select;
      if (x->UhdmType() != uhdmref_obj && !indexed) {
        if (i == 0) return false;
        refuse(h,
               "hierarchical reference of a path that is not of generate "
               "blocks: " +
                   std::string(h->VpiName()));
      }
      const std::string bn(x->VpiName());
      bool found = false, isFor = false;
      std::vector<std::tuple<std::string, bool, const any*>> next;
      for (const auto& [n, f, b] : level)
        if (!n.empty() && n == bn) {
          found = true;
          isFor = f;
          if (const named_begin* nb = any_cast<const named_begin*>(b))
            if (nb->Stmts())
              for (const any* y : *nb->Stmts()) blocks(y, next);
        }
      if (!found) {
        if (i == 0) return false;
        refuse(h,
               "hierarchical reference into a generate block that the "
               "path does not name: " +
                   std::string(h->VpiName()));
      }
      if (isFor != indexed)
        refuse(h, std::string(isFor ? "hierarchical reference into a "
                                      "generate loop of no index: "
                                    : "hierarchical reference of an index "
                                      "of a generate block that is not a "
                                      "loop: ") +
                      std::string(h->VpiName()));
      loops += isFor;
      key += bn + ".";
      level = std::move(next);
    }
    const any* last = el->back();
    if (last->UhdmType() != uhdmref_obj)
      refuse(h, "select of a net of a generate block by its path: " +
                    std::string(h->VpiName()));
    key += std::string(last->VpiName());
    return true;
  }

  // The hoisted net `raw` of the block of m_genPath, or null.
  Hoist* hoistOf(const std::string& raw) {
    if (m_genHoist.empty()) return nullptr;
    std::string key;
    for (const auto& [n, f] : m_genPath) {
      if (n.empty()) return nullptr;
      key += n + ".";
    }
    const auto it = m_genHoist.find(key + raw);
    return it == m_genHoist.end() ? nullptr : &it->second;
  }

  // The index of the element of the block of m_genPath: its loops'.
  std::string hoistIndex() const {
    std::string r;
    for (const std::string& k : m_genLoopVars)
      r += (r.empty() ? "(" : ", ") + k;
    return r.empty() ? r : r + ")";
  }

  // Declares the architecture's signal of a hoisted net of type t: of a
  // dimension per loop, of its range (of generics and literals; one that
  // reads an outer loop's index is refused).  Of one type in each block
  // that declares it.
  void hoistDecl(Hoist& h, const any* o, const std::string& t, const Shape& sh,
                 const typespec* ts) {
    if (!h.type.empty()) {
      if (h.type != t)
        refuse(o, "net of a generate block named by its path of two types: " +
                      std::string(o->VpiName()));
      return;
    }
    if (m_genLoopVars.size() != h.loops)
      refuse(o,
             "net of a generate block named by its path of another "
             "depth of loops: " +
                 std::string(o->VpiName()));
    h.type = t;
    h.sh = sh;
    h.ts = ts;
    if (h.loops == 0) {
      m_hoistDecls += "  signal " + h.name + " : " + t + ";\n";
      return;
    }
    std::string dims;
    for (const std::string& r : m_genRanges) {
      for (const std::string& k : m_genLoopVars)
        if (r.find(k) != std::string::npos)
          refuse(o,
                 "net of a generate block named by its path, of a loop "
                 "whose range reads an outer loop's index: " +
                     std::string(o->VpiName()));
      dims += (dims.empty() ? "" : ", ") + r;
    }
    m_hoistDecls += "  type " + h.name + "_t is array (" + dims + ") of " + t +
                    ";\n  signal " + h.name + " : " + h.name + "_t;\n";
  }

  // The object of a reference to a hoisted net, `gb[1].x`: its element
  // of the architecture's signal; null for another path.
  const Obj* genRefObj(const any* e) {
    const hier_path* h = any_cast<const hier_path*>(e);
    if (h == nullptr || m_genHoist.empty() || m_module == nullptr)
      return nullptr;
    if (const auto it = m_objs.find(e); it != m_objs.end()) return &it->second;
    std::string key;
    size_t loops = 0;
    if (!genPathOf(m_module, h, key, loops)) return nullptr;
    const auto it = m_genHoist.find(key);
    if (it == m_genHoist.end()) return nullptr;
    if (!m_genPath.empty())
      refuse(e,
             "hierarchical reference to a net of a generate block from "
             "a generate block: " +
                 std::string(h->VpiName()));
    const Hoist& x = it->second;
    std::string idx;
    for (const any* p : *h->Path_elems())
      if (const bit_select* b = any_cast<const bit_select*>(p))
        idx += (idx.empty() ? "" : ", ") + intex(b->VpiIndex());
    Obj ob;
    ob.name = x.name + (idx.empty() ? "" : "(" + idx + ")");
    ob.sh = x.sh;
    ob.ts = x.ts;
    ob.sgn = false;
    if (ob.sh.k == Shape::Vec && x.ts) {
      int64_t l = 0, r = 0;
      if (!vecBounds(x.ts, l, r))
        refuse(e,
               "net of a generate block named by its path of bounds "
               "that are not constant: " +
                   std::string(h->VpiName()));
      const int64_t w = (l > r ? l - r : r - l) + 1;
      ob.sh.width = std::to_string(w);
      m_widths[ob.name] = w;
      m_downto[ob.name] = l >= r;
      m_bounds[ob.name] = {std::min(l, r), std::max(l, r)};
      ob.dims = pdims(x.ts, e);
    } else {
      m_widths[ob.name] = 1;
    }
    m_types[ob.name] = x.type;
    m_objs[e] = ob;
    return &m_objs[e];
  }

  // The name of a generate block; empty if unnamed.
  static std::string genRaw(const any* blk) {
    if (const named_begin* nb = any_cast<const named_begin*>(blk))
      return std::string(nb->VpiName());
    return "";
  }

  std::string genBranch(const any* blk, const std::string& scheme, int d,
                        std::map<const any*, int>& drivers, bool inFor,
                        std::set<std::string>& names) {
    const std::string label = genLabel(blk, d, names);
    std::string decls, items;
    m_genPath.emplace_back(genRaw(blk), false);
    try {
      genItems(blk, d + 1, drivers, inFor, names, decls, items);
    } catch (...) {
      m_genPath.pop_back();
      throw;
    }
    m_genPath.pop_back();
    return ind(d) + label + " : " + scheme + " generate\n" +
           (decls.empty() ? "" : decls + ind(d) + "begin\n") + items + ind(d) +
           "end generate " + label + ";\n";
  }

  // `for (genvar i = A; i < B; i++)`: `for k in A to B - 1 generate`.
  std::string genFor(const gen_for* g, int d,
                     std::map<const any*, int>& drivers,
                     std::set<std::string>& names) {
    const any* init = g->VpiForInitStmt();
    if (init == nullptr && g->VpiForInitStmts() &&
        g->VpiForInitStmts()->size() == 1)
      init = g->VpiForInitStmts()->front();
    const any* inc = g->VpiForIncStmt();
    if (inc == nullptr && g->VpiForIncStmts() &&
        g->VpiForIncStmts()->size() == 1)
      inc = g->VpiForIncStmts()->front();
    const assignment* a = any_cast<const assignment*>(init);
    if (a == nullptr || a->Lhs() == nullptr || a->Rhs() == nullptr)
      refuse(g, "generate loop of no single initialization");
    const any* var = a->Lhs();
    const any* from = a->Rhs();
    if (!intOnly(from)) refuse(from, "loop bound that is not an integer");
    const Head h = loopHead(g, var, from, g->VpiCondition(), inc);
    const std::string raw(var->VpiName());
    if (m_loopVarByName.count(raw))
      refuse(g, "generate loop over the genvar of a loop around it");
    const std::string label = genLabel(g->VpiStmt(), d, names);
    std::string k = "sv_" + std::string(label) + "_i";
    while (names.count(lower(k))) k += "_";
    names.insert(lower(k));
    m_loopVarByName[raw] = k;
    m_genParams.insert(k);
    // Its ends at the parameters' values here: an index that leaves its
    // vector at other values of the generics stops the VHDL elaboration.
    if (int64_t va = 0, vb = 0; constEval(from, va) && constEval(h.bound, vb)) {
      const int64_t last = h.op == vpiLtOp   ? vb - 1
                           : h.op == vpiGtOp ? vb + 1
                                             : vb;
      if (h.up ? va <= last : va >= last) m_loopRange[k] = {va, last};
    }
    std::string decls, items;
    m_genPath.emplace_back(genRaw(g->VpiStmt()), true);
    m_genRanges.push_back(h.range);
    m_genLoopVars.push_back(k);
    try {
      genItems(g->VpiStmt(), d + 1, drivers, true, names, decls, items);
    } catch (...) {
      m_loopVarByName.erase(raw);
      m_genPath.pop_back();
      m_genRanges.pop_back();
      m_genLoopVars.pop_back();
      throw;
    }
    m_loopVarByName.erase(raw);
    m_genPath.pop_back();
    m_genRanges.pop_back();
    m_genLoopVars.pop_back();
    return ind(d) + label + " : for " + k + " in " + h.range + " generate\n" +
           (decls.empty() ? "" : decls + ind(d) + "begin\n") + items + ind(d) +
           "end generate " + label + ";\n";
  }

  // The source text of `x`, of one line.
  static bool sourceText(const any* x, std::string& t) {
    if (x == nullptr || x->VpiLineNo() == 0 ||
        x->VpiLineNo() != x->VpiEndLineNo() || x->VpiColumnNo() == 0 ||
        x->VpiEndColumnNo() <= x->VpiColumnNo())
      return false;
    std::ifstream in{std::filesystem::path(std::string(x->VpiFile()))};
    std::string line;
    for (uint32_t n = 1; n <= x->VpiLineNo(); n++)
      if (!std::getline(in, line)) return false;
    if (x->VpiEndColumnNo() - 1 > line.size()) return false;
    t = line.substr(x->VpiColumnNo() - 1,
                    x->VpiEndColumnNo() - x->VpiColumnNo());
    return true;
  }

  // Whether the source text of `x` names nothing but the keywords of a
  // net's type (`wire [3:0]`, `logic signed`): no parameter, genvar or
  // type name, whose value or meaning the elaborated scope folds.
  static bool literalType(const any* x) {
    std::string t;
    if (!sourceText(x, t)) return false;
    static const std::set<std::string> kw{"wire", "tri", "uwire",  "logic",
                                          "reg",  "bit", "signed", "unsigned"};
    for (size_t i = 0; i < t.size();) {
      const unsigned char c = t[i];
      if (std::isalpha(c) || c == '_' || c == '$' || c == '`' || c == '\\') {
        size_t j = i + 1;
        while (j < t.size() &&
               (std::isalnum(static_cast<unsigned char>(t[j])) || t[j] == '_' ||
                t[j] == '$'))
          j++;
        if (!kw.count(t.substr(i, j - i))) return false;
        i = j;
      } else if (std::isdigit(c) || std::isspace(c) || c == '[' || c == ']' ||
                 c == ':') {
        i++;
      } else {
        return false;
      }
    }
    return true;
  }

  // The nets of a generate block that the definition does not hold.  The
  // definition drops a net declaration of a generate block (`wire t;`),
  // which its elaborated scopes hold: each is declared (`signal`) of its
  // type there, the same at every scope (each iteration, each instance)
  // and of a text of no parameter or genvar.  A name that only the whole
  // left side of a continuous assignment of the block names is an
  // implicit net (IEEE 1800-2017 6.10), a 1-bit wire, which no scope
  // holds: a std_logic.  Of a block of no name (whose scopes are not
  // found by it) or of a `default_nettype other than wire, it is refused.
  template <typename Signal, typename Why>
  void genNets(const std::vector<const any*>& v, Signal& signal, Why& why) {
    std::set<std::string> held;  // of the definition's declarations
    for (const any* x : v)
      if (const assignment* as = any_cast<const assignment*>(x))
        if (as->Lhs()) held.insert(std::string(as->Lhs()->VpiName()));
    // The unbound names that a continuous assignment writes whole.
    std::vector<const ref_obj*> lhs;
    std::set<std::string> lhsNames;
    for (const any* x : v)
      if (const cont_assign* ca = any_cast<const cont_assign*>(x))
        if (const ref_obj* r = any_cast<const ref_obj*>(ca->Lhs());
            r && ca->Lhs()->UhdmType() == uhdmref_obj &&
            r->Actual_group() == nullptr) {
          const std::string n(r->VpiName());
          if (n.find("::") == std::string::npos && !held.count(n) &&
              !m_objByName.count(n) && !m_genNetWhy.count(n) &&
              lhsNames.insert(n).second)
            lhs.push_back(r);
        }
    const bool named =
        std::none_of(m_genPath.begin(), m_genPath.end(),
                     [](const auto& e) { return e.first.empty(); });
    if (!named) {
      if (!lhs.empty())
        refuse(lhs.front(),
               "net of a generate block of no name (its declaration is not "
               "in the definition): " +
                   std::string(lhs.front()->VpiName()));
      return;
    }
    const auto per = genScopes(m_genPath);
    size_t scopes = 0;
    std::map<std::string, std::vector<const nets*>> byName;
    std::vector<std::string> order;
    for (const auto& scs : per)
      for (const gen_scope* sc : scs) {
        scopes++;
        if (sc->Nets())
          for (const nets* n : *sc->Nets()) {
            const std::string raw(n->VpiName());
            if (held.count(raw)) continue;
            auto& vn = byName[raw];
            if (vn.empty()) order.push_back(raw);
            vn.push_back(n);
          }
      }
    // A net that is not translated: a use of it is refused, with why.
    for (const std::string& raw : order) {
      const auto& vn = byName.at(raw);
      try {
        if (vn.size() != scopes)
          refuse(
              vn.front(),
              "generate block net that its scopes do not all declare: " + raw);
        std::string key;
        for (const nets* n : vn) {
          const logic_net* ln = any_cast<const logic_net*>(n);
          if (ln == nullptr)
            refuse(n, "generate block net that is not a logic net: " + raw);
          const int nt = ln->VpiNetType();
          if (nt != 0 && nt != vpiWire && nt != vpiTri && nt != vpiUwire)
            refuse(ln, "generate block net of a type other than wire: " + raw);
          const typespec* ts = actualTs(ln->Typespec());
          if (ts == nullptr || any_cast<const logic_typespec*>(ts) == nullptr)
            refuse(ln, "generate block net that is not of bits: " + raw);
          if (!literalType(ts))
            refuse(ln,
                   "generate block net of a type that names a parameter, a "
                   "genvar or a type (its scopes hold its values): " +
                       raw);
          std::string k = std::to_string(objSigned(ln, ts));
          if (const VectorOfrange* rs = rangesOf(ln); rs && !rs->empty()) {
            int64_t l = 0, r = 0;
            if (rs->size() > 1 || !vecBounds(ts, l, r))
              refuse(ln,
                     "generate block net that is not a bit or a vector of "
                     "constant bounds: " +
                         raw);
            k += ":" + std::to_string(l) + ":" + std::to_string(r);
          }
          if (key.empty()) key = k;
          if (k != key)
            refuse(ln,
                   "generate block net of a type that differs between its "
                   "scopes: " +
                       raw);
        }
        signal(vn.front(),
               actualTs(any_cast<const logic_net*>(vn.front())->Typespec()));
      } catch (const Refusal& r) {
        why(raw, r.what);
      }
    }
    for (const ref_obj* r : lhs) {
      const std::string n(r->VpiName());
      if (byName.count(n)) continue;
      if (const std::string t = defaultNettype(r); t != "wire") {
        std::string w = "implicit net under `default_nettype ";
        w += t;
        w += ": ";
        w += n;
        refuse(r, w);
      }
      signal(r, nullptr);
    }
  }

  // The `default_nettype at `at`: of the last directive before it in its
  // file (`resetall is wire), else "wire" unless another source of the
  // design sets another anywhere (whose order is not known here; that one
  // is returned).
  std::string defaultNettype(const any* at) {
    static const std::regex dn("`(default_nettype\\s+(\\w+)|resetall)");
    auto scan = [&](const std::string& f, uint32_t before, std::string& last) {
      std::ifstream in{std::filesystem::path(f)};
      std::string line;
      for (uint32_t n = 1; std::getline(in, line) && n < before; n++)
        for (std::sregex_iterator it(line.begin(), line.end(), dn), e; it != e;
             ++it)
          last = (*it)[2].matched ? std::string((*it)[2]) : "wire";
    };
    std::string last;
    const std::string file(at->VpiFile());
    scan(file, at->VpiLineNo(), last);
    if (!last.empty()) return last;
    if (m_fileNettype.empty()) {
      std::set<std::string> files;
      auto add = [&](const auto* v) {
        if (v)
          for (const auto* x : *v) files.insert(std::string(x->VpiFile()));
      };
      add(m_design->AllModules());
      add(m_design->AllPackages());
      add(m_design->AllInterfaces());
      for (const std::string& f : files) scan(f, UINT32_MAX, m_fileNettype[f]);
    }
    for (const auto& [f, l] : m_fileNettype)
      if (f != file && !l.empty() && l != "wire") return l;
    return "wire";
  }

  // The items of a generate block: its declarations (bits and vectors
  // with no initializer), continuous assignments, processes and nested
  // generate statements.  A combinational process of a for generate
  // would drive the whole of each signal it writes: refused.
  void genItems(const any* blk, int d, std::map<const any*, int>& drivers,
                bool inFor, std::set<std::string>& names, std::string& decls,
                std::string& items) {
    // The items, a `generate ... endgenerate` region's in place.
    std::vector<const any*> v;
    std::function<void(const any*)> items_of = [&](const any* x) {
      if (x == nullptr) return;
      const VectorOfany* st = nullptr;
      if (const named_begin* nb = any_cast<const named_begin*>(x)) {
        st = nb->Stmts();
      } else if (const begin* b = any_cast<const begin*>(x)) {
        st = b->Stmts();
      } else if (const gen_region* r = any_cast<const gen_region*>(x)) {
        items_of(r->VpiStmt());
        return;
      } else {
        v.push_back(x);
        return;
      }
      if (st) {
        for (const any* y : *st) {
          if (y->UhdmType() == uhdmgen_region) {
            items_of(y);
          } else {
            v.push_back(y);
          }
        }
      }
    };
    items_of(blk);
    // The block's functions: of the elaborated scopes, the definition holds
    // none.  Translated when of one instance and of no for generate (else
    // a call of one is refused).
    m_genFnScopes.emplace_back();
    struct PopFns {
      std::vector<std::map<std::string, const Fn*>>* v;
      ~PopFns() { v->pop_back(); }
    } popFns{&m_genFnScopes};
    if (std::none_of(m_genPath.begin(), m_genPath.end(),
                     [](const auto& e) { return e.first.empty(); })) {
      const auto per = genScopeFns(m_genPath);
      std::set<std::string> fnNames;
      for (const auto& fv : per)
        for (const task_func* f : fv) fnNames.insert(std::string(f->VpiName()));
      const bool ofFor = std::any_of(m_genPath.begin(), m_genPath.end(),
                                     [](const auto& e) { return e.second; });
      if (!fnNames.empty() && (ofFor || per.size() != 1)) {
        for (const std::string& n : fnNames) m_genFnScopes.back()[n] = nullptr;
      } else if (!fnNames.empty()) {
        // The elaborated body holds a parameter's value, not the parameter:
        // of a function whose text names one that an instance may set, it
        // would hold one instance's.
        for (const task_func* f : per.front())
          if (const std::string pn = namedParam(f); !pn.empty())
            refuse(f, "function of a generate block that reads a parameter: " +
                          pn);
        auto declare = [&](const any* at, const std::string& n) {
          if (!names.insert(lower(n)).second)
            refuse(at,
                   "two names that differ only in case, or a name declared "
                   "twice: " +
                       n);
        };
        decls += functions(per.front(), declare);
        for (const task_func* f : per.front())
          m_genFnScopes.back()[std::string(f->VpiName())] = &m_fns.at(f);
      }
    }
    // The block's own objects hide the module's of their names.
    std::vector<std::pair<std::string, std::optional<Obj>>> savedObj;
    std::vector<std::pair<std::string, const any*>> savedKey;
    std::vector<std::pair<std::string, std::optional<std::string>>> savedWhy;
    auto restore = [&]() {
      for (auto it = savedObj.rbegin(); it != savedObj.rend(); ++it) {
        if (it->second)
          m_objByName[it->first] = *it->second;
        else
          m_objByName.erase(it->first);
      }
      for (auto it = savedKey.rbegin(); it != savedKey.rend(); ++it) {
        if (it->second)
          m_keyByName[it->first] = it->second;
        else
          m_keyByName.erase(it->first);
      }
      for (auto it = savedWhy.rbegin(); it != savedWhy.rend(); ++it) {
        if (it->second)
          m_genNetWhy[it->first] = *it->second;
        else
          m_genNetWhy.erase(it->first);
      }
    };
    // A net of the block that is not translated, and why.
    auto why = [&](const std::string& raw, const std::string& w) {
      const auto it = m_genNetWhy.find(raw);
      savedWhy.emplace_back(raw, it == m_genNetWhy.end()
                                     ? std::nullopt
                                     : std::optional<std::string>(it->second));
      m_genNetWhy[raw] = w;
    };
    // A signal of the block, of the object `o` of type `ts` (null: a
    // std_logic).
    auto signal = [&](const any* o, const typespec* ts) {
      const std::string raw(o->VpiName());
      if (names.count(lower(raw)))
        refuse(o, "generate block object of a name declared twice: " + raw);
      Shape sh;
      sh.width = "1";
      const std::string n = vname(raw);
      const std::string t = ts ? vhdlType(ts, o, sh, n) : "std_logic";
      if (Hoist* h = hoistOf(raw)) {
        // Named from outside the block: an alias of its element of the
        // architecture's signal.
        if (twoState(ts))
          refuse(o,
                 "net of a generate block named by its path that is of "
                 "a 2-state type: " +
                     raw);
        hoistDecl(*h, o, t, sh, ts);
        decls += ind(d) + "alias " + n + " : " + t + " is " + h->name +
                 hoistIndex() + ";\n";
      } else {
        decls += ind(d);
        decls += "signal ";
        decls += n;
        decls += " : ";
        decls += t;
        if (twoState(ts))
          decls += sh.k == Shape::Bit ? " := '0'" : " := (others => '0')";
        decls += ";\n";
      }
      const auto ob = m_objByName.find(raw);
      savedObj.emplace_back(raw, ob == m_objByName.end()
                                     ? std::nullopt
                                     : std::optional<Obj>(ob->second));
      const auto kb = m_keyByName.find(raw);
      savedKey.emplace_back(raw,
                            kb == m_keyByName.end() ? nullptr : kb->second);
      addObj(o, n, sh, t, ts);
    };
    try {
      genNets(v, signal, why);
      for (const any* x : v) {
        switch (x->UhdmType()) {
          case uhdmassignment: {
            const assignment* as = any_cast<const assignment*>(x);
            const any* o = as->Lhs();
            if (o == nullptr || (o->UhdmType() != uhdmlogic_var &&
                                 o->UhdmType() != uhdmlogic_net))
              refuse(x, "generate item assignment");
            if (as->Rhs())
              refuse(x, "generate block variable with an initial value");
            const ref_typespec* rt =
                o->UhdmType() == uhdmlogic_var
                    ? any_cast<const variables*>(o)->Typespec()
                    : any_cast<const logic_net*>(o)->Typespec();
            signal(o, actualTs(rt));
            break;
          }
          case uhdmcont_assign:
            items += indented(
                contAssign(any_cast<const cont_assign*>(x), drivers), d);
            break;
          case uhdmalways: {
            const always* al = any_cast<const always*>(x);
            if (inFor) {
              const any* b = al->Stmt();
              const event_control* ec = any_cast<const event_control*>(b);
              if (al->VpiAlwaysType() == vpiAlwaysComb ||
                  (ec && ec->VpiCondition() == nullptr))
                refuse(x, "combinational process in a for generate");
            }
            items += indented(driverProcess(al, drivers), d);
            break;
          }
          case uhdmgen_for:
          case uhdmgen_if:
          case uhdmgen_if_else:
            items += genStmt(x, d, drivers, inFor, names);
            break;
          case uhdmref_module: {
            // An instance: of its elaborated instances in the block's
            // scopes (each iteration's, each branch's).
            const ref_module* rm = any_cast<const ref_module*>(x);
            const module_inst* cd = defOf(rm->VpiDefName());
            if (cd == nullptr && ifcDef(rm->VpiDefName()))
              refuse(x, "interface instance in a generate block: " +
                            std::string(rm->VpiName()));
            // An interface port's members' directions are of the
            // module's instances, not of its blocks'.
            if (cd && cd->Ports())
              for (const port* p : *cd->Ports())
                if (any_cast<const interface_typespec*>(
                        actualTs(p->Typespec())))
                  refuse(x,
                         "instance in a generate block of a module of an "
                         "interface port: " +
                             std::string(rm->VpiName()));
            // Of a `generate ... endgenerate` region of the module: an
            // instance of the module's scope.
            if (m_genPath.empty()) {
              items += indented(instance(m_module, rm), d);
              break;
            }
            const std::vector<const module_inst*> elab = genInsts(rm);
            // Of no elaborated instance (a branch not taken at any of the
            // module's instances): its values are checked at none.
            if (elab.empty())
              refuse(x,
                     "instance in a generate block of no elaborated "
                     "instance: " +
                         std::string(rm->VpiName()));
            items += indented(instance(m_module, rm, &elab), d);
            break;
          }
          case uhdmassert_stmt:
          case uhdmassume:
          case uhdmcover:
          case uhdmrestrict:
            items += dropAssertion(x, d);
            break;
          default:
            refuse(x, "generate item " + std::string(UhdmName(x->UhdmType())));
        }
      }
    } catch (...) {
      restore();
      throw;
    }
    restore();
  }

  // An edge of the event list: the 1-bit signal and whether it is rising.
  struct Edge {
    const any* sig = nullptr;
    bool rising = true;
  };

  void edges(const any* c, std::vector<Edge>& v, const any* at) {
    const operation* o = any_cast<const operation*>(c);
    if (o == nullptr) refuse(at, "event control that is not of edges");
    if (o->VpiOpType() == vpiEventOrOp || o->VpiOpType() == vpiListOp) {
      if (o->Operands())
        for (const any* a : *o->Operands()) edges(a, v, at);
      return;
    }
    if (o->VpiOpType() != vpiPosedgeOp && o->VpiOpType() != vpiNegedgeOp)
      refuse(at, "event control that is not of edges");
    const any* s = o->Operands() ? o->Operands()->front() : nullptr;
    if (s == nullptr || s->UhdmType() != uhdmref_obj ||
        refObj(s).sh.k != Shape::Bit)
      refuse(at, "edge of a signal that is not one bit");
    v.push_back({s, o->VpiOpType() == vpiPosedgeOp});
  }

  // Whether `c` tests the reset `r` active: r / !r / ~r / r == 1'b1 ...
  bool resetTest(const any* c, const Edge& r) {
    const operation* o = any_cast<const operation*>(c);
    if (c->UhdmType() == uhdmref_obj)
      return r.rising && refObj(c).name == refObj(r.sig).name;
    if (o && (o->VpiOpType() == vpiNotOp || o->VpiOpType() == vpiBitNegOp) &&
        o->Operands() && o->Operands()->size() == 1) {
      const any* a = o->Operands()->front();
      return !r.rising && a->UhdmType() == uhdmref_obj &&
             refObj(a).name == refObj(r.sig).name;
    }
    return false;
  }

  // Whether a statement refers to an object.
  class RefersTo : public UhdmListener {
   public:
    explicit RefersTo(const any* o) : m_o(o) {}
    bool found = false;
    void enterRef_obj(const ref_obj* r) final {
      if (r->Actual_group() == m_o) found = true;
    }

   private:
    const any* m_o;
  };
  static bool refersTo(const any* s, const any* o) {
    RefersTo r(o);
    r.listenAny(s);
    return r.found;
  }

  // The blocks of a process body that declare variables.
  static void blocksOf(const any* s, std::vector<const scope*>& v) {
    if (s == nullptr) return;
    switch (s->UhdmType()) {
      case uhdmbegin:
      case uhdmnamed_begin: {
        v.push_back(any_cast<const scope*>(s));
        const auto* ss = s->UhdmType() == uhdmbegin
                             ? any_cast<const begin*>(s)->Stmts()
                             : any_cast<const named_begin*>(s)->Stmts();
        if (ss)
          for (const any* x : *ss) blocksOf(x, v);
        return;
      }
      case uhdmif_stmt:
        blocksOf(any_cast<const if_stmt*>(s)->VpiStmt(), v);
        return;
      case uhdmif_else:
        blocksOf(any_cast<const if_else*>(s)->VpiStmt(), v);
        blocksOf(any_cast<const if_else*>(s)->VpiElseStmt(), v);
        return;
      case uhdmcase_stmt:
        if (const auto* cs = any_cast<const case_stmt*>(s)->Case_items())
          for (const case_item* ci : *cs) blocksOf(ci->Stmt(), v);
        return;
      case uhdmfor_stmt:
        blocksOf(any_cast<const for_stmt*>(s)->VpiStmt(), v);
        return;
      default:
        return;
    }
  }

  // The variables of the blocks of a process (`begin : b logic [3:0] t;`):
  // variables of the VHDL process, of their own names, which no other
  // object of the architecture or of the process may have.  A static one
  // keeps its value from run to run, as a process variable does; its
  // initializer, of constants, is its initial value.  An automatic one is
  // set at each entry of its block: to its initializer, else to X (0 of a
  // 2-state type).
  std::string declareLocals(const any* body, bool once = false) {
    std::vector<const scope*> blocks;
    blocksOf(body, blocks);
    std::string decls;
    // The architecture's objects, their process variables (`v_x`) and its
    // functions; the names of the translation's own (`sv_...`).
    std::set<std::string> taken;
    for (const auto& [n, t] : m_types) {
      taken.insert(lower(n));
      taken.insert(lower(varName(n)));
    }
    for (const auto& [k, f] : m_fns) taken.insert(lower(f.name));
    if (m_archNames) taken.insert(m_archNames->begin(), m_archNames->end());
    for (const scope* sc : blocks) {
      if (sc->Variables() == nullptr) continue;
      const VectorOfany* ss = sc->UhdmType() == uhdmbegin
                                  ? any_cast<const UHDM::begin*>(sc)->Stmts()
                                  : any_cast<const named_begin*>(sc)->Stmts();
      if (ss)
        for (const any* x : *ss)
          if (const assignment* as = any_cast<const assignment*>(x))
            if (as->Lhs() && as->Lhs()->UhdmType() != uhdmref_obj)
              m_localInit[as->Lhs()] = as->Rhs();
      for (const variables* lv : *sc->Variables()) {
        if (m_loopOnly.count(lv)) continue;  // a loop parameter
        const std::string raw(lv->VpiName());
        if (!bitsVar(lv))
          refuse(lv, "variable of a block that is not of bits: " + raw);
        const typespec* ts = actualTs(lv->Typespec());
        const std::string n = vname(raw);
        if (lower(raw).rfind("sv_", 0) == 0 || !taken.insert(lower(n)).second)
          refuse(lv,
                 "variable of a block of the name of another object: " + raw);
        Shape sh;
        const std::string t = vhdlType(ts, lv, sh, n);
        addObj(lv, n, sh, t, ts, false);
        m_locals.insert(lv);
        std::string iv;
        Target tg;
        tg.text = n;
        tg.width = sh.k == Shape::Bit ? "1" : std::to_string(widthOf(ts));
        tg.bit = sh.k == Shape::Bit;
        tg.ts = ts;
        const std::string unset =
            twoState(ts) ? (sh.k == Shape::Bit ? "'0'" : "(others => '0')")
                         : (sh.k == Shape::Bit ? "'X'" : "(others => 'X')");
        const any* init = lv->Expr();
        if (const auto it = m_localInit.find(lv); it != m_localInit.end())
          init = it->second;
        if (lv->VpiAutomatic()) {
          if (init == nullptr) {
            std::string& e = m_localEntry[sc];
            e += n;
            e += " := ";
            e += unset;
            e += ";\n";
          }
        } else if (init) {
          std::set<std::string> rd;
          reads(init, rd);
          if (rd.empty()) {
            iv = " := " + value(tg, init);
          } else if (once && sc == body) {
            // Of the block of a process run once: set at its entry, where
            // the signals still have their initial values (the process
            // sets them at its end).
            std::string& e = m_localEntry[sc];
            e += n;
            e += " := ";
            e += value(tg, init);
            e += ";\n";
          } else {
            refuse(init,
                   "initializer of a static variable of a block that reads "
                   "a signal");
          }
        } else if (twoState(ts)) {
          iv = " := " + unset;
        }
        decls += "    variable ";
        decls += n;
        decls += " : ";
        decls += t;
        decls += iv;
        decls += ";\n";
      }
    }
    return decls;
  }

  void dropLocals() {
    for (const any* x : m_locals) {
      if (const auto it = m_objs.find(x); it != m_objs.end()) {
        m_types.erase(it->second.name);
        m_widths.erase(it->second.name);
        m_downto.erase(it->second.name);
        m_bounds.erase(it->second.name);
        m_objs.erase(it);
      }
    }
    m_locals.clear();
    m_localEntry.clear();
    m_localInit.clear();
  }

  std::string process(const process_stmt* p) {
    struct Drop {
      Impl* i;
      ~Drop() { i->dropLocals(); }
    } drop{this};
    return processText(p);
  }

  // An initial process the declarations' values cannot hold (it reads a
  // signal, or declares a variable): a process that runs once, from time 0,
  // and then waits forever.  As in a combinational process, its blocking
  // assignments are to variables, which start from their signals and set
  // them at its end.
  std::string initialText(const process_stmt* p) {
    const any* body = any_cast<const initial*>(p)->Stmt();
    std::string decls = declareLocals(body, true), init, fin;
    std::set<const any*> w;
    written(body, w);
    for (const any* x : m_locals) w.erase(x);
    std::set<std::string> byName;
    for (const any* x : w) {
      const Obj* o = objOf(x);
      if (o == nullptr || pkgVarOf(x))
        refuse(p,
               "initial process that writes an object that is not a "
               "signal of its module: " +
                   std::string(x->VpiName()));
      if (m_shared.count(x))
        refuse(p, "initial process that writes a part of a signal: " +
                      std::string(x->VpiName()));
      if (m_inits.count(std::string(x->VpiName())))
        refuse(p, "object that two initial processes write");
      byName.insert(o->name);
    }
    m_procVars.clear();
    for (const std::string& name : byName) {
      m_procVars.insert(name);
      const std::string v = varName(name);
      decls += "    variable " + v + " : " + m_types.at(name) + ";\n";
      init.append("    ").append(v).append(" := ").append(name).append(";\n");
      fin.append("    ").append(name).append(" <= ").append(v).append(";\n");
    }
    struct Reset {
      Impl* i;
      ~Reset() {
        for (auto& [k, o] : i->m_objs) o.variable = false;
        i->m_procVars.clear();
        i->m_postponed.clear();
      }
    } reset{this};
    for (auto& [k, o] : m_objs) o.variable = m_procVars.count(o.name) != 0;
    std::string b;
    m_guards.clear();
    m_postponed.clear();
    stmt(body, 2, b, true);
    if (!m_postponed.empty())
      refuse(p, "initial process with an immediate assertion");
    return "  process\n" + decls + "  begin\n" + init + b + fin +
           "    wait;\n  end process;\n";
  }

  std::string processText(const process_stmt* p) {
    if (m_initProcs.count(p)) return initialText(p);
    const always* al = any_cast<const always*>(p);
    if (al == nullptr) refuse(p, "initial or final process");
    const int type = al->VpiAlwaysType();
    if (type == vpiAlwaysLatch) refuse(p, "always_latch");
    const any* body = al->Stmt();
    const event_control* ec = any_cast<const event_control*>(body);
    bool comb = type == vpiAlwaysComb;
    std::vector<Edge> evs;
    if (ec) {
      body = ec->Stmt();
      const any* c = ec->VpiCondition();
      if (c == nullptr) {
        comb = true;  // @*
      } else {
        edges(c, evs, p);
      }
    } else if (!comb) {
      refuse(p, "always without an event control");
    }
    std::string out;
    const std::string locals = declareLocals(body);
    if (comb) {
      if (!evs.empty()) refuse(p, "always_comb with edges");
      std::set<const any*> w;
      written(body, w);
      for (const any* x : m_locals) w.erase(x);
      std::string decls = locals, init, fin;
      m_procVars.clear();
      // The objects the process assigns whole before anything else reads or
      // branches: their variables need not start from the signal (which
      // would read the process's own output).
      std::set<const any*> first;
      {
        std::vector<const any*> top;
        if (const begin* bg = any_cast<const begin*>(body)) {
          if (bg->Stmts()) top.assign(bg->Stmts()->begin(), bg->Stmts()->end());
        } else {
          top.push_back(body);
        }
        std::set<const any*> readSoFar;
        for (const any* st : top) {
          const assignment* as = any_cast<const assignment*>(st);
          if (as == nullptr || as->Lhs() == nullptr ||
              as->Lhs()->UhdmType() != uhdmref_obj)
            break;
          std::set<std::string> rd;
          reads(as->Rhs(), rd);
          const any* x = writtenObj(as->Lhs());
          bool selfRead = false;
          for (const auto& [k, ob] : m_objs)
            if (k == x && rd.count(ob.name)) selfRead = true;
          if (x && !selfRead) first.insert(x);
        }
      }
      // By name, not by address: the output is the same from run to run,
      // and the net and the variable of a name are one object.
      std::set<std::string> firstNames;
      for (const any* x : first)
        if (const Obj* o = objOf(x)) firstNames.insert(o->name);
      std::set<std::string> byName;
      for (const any* x : w) {
        const Obj* o = objOf(x);
        if (o == nullptr && pkgVarOf(x))
          if (const auto it = m_pkgVarRefused.find(pkgVarOf(x));
              it != m_pkgVarRefused.end())
            refuse(p,
                   "assignment to a package variable that is not "
                   "translated (" +
                       it->second + "): " + std::string(x->VpiName()));
        if (o == nullptr)
          refuse(p, "assignment to an object that is not a signal");
        // A process variable stands for what a combinational process
        // writes: not of a package signal's selected name.
        if (pkgVarOf(x))
          refuse(p, "combinational process that writes a package variable: " +
                        std::string(x->VpiName()));
        byName.insert(o->name);
      }
      for (const std::string& name : byName) {
        m_procVars.insert(name);
        const std::string v = varName(name);
        decls.append("    variable ")
            .append(v)
            .append(" : ")
            .append(m_types.at(name))
            .append(";\n");
        if (!firstNames.count(name))
          init.append("    ").append(v).append(" := ").append(name).append(
              ";\n");
        const any* sx = nullptr;
        for (const any* x : w)
          if (const Obj* o = objOf(x);
              o && o->name == name && m_shared.count(x))
            sx = x;
        if (sx)
          fin += sharedWriteBack(body, sx, name, v);
        else
          fin.append("    ").append(name).append(" <= ").append(v).append(
              ";\n");
      }
      // The variables stand for their signals inside the process.
      for (auto& [k, o] : m_objs) o.variable = m_procVars.count(o.name) != 0;
      std::string b;
      m_combAssert = true;
      m_guards.clear();
      m_postponed.clear();
      try {
        stmt(body, 2, b, true);
      } catch (...) {
        m_combAssert = false;
        throw;
      }
      m_combAssert = false;
      for (auto& [k, o] : m_objs) o.variable = false;
      out += "  process (all)\n" + decls + "  begin\n" + init + b + fin +
             "  end process;\n";
      if (!m_postponed.empty()) {
        // The assertions, on the last delta cycle of a time step in which
        // the process would run: on the signals it reads (always_comb: but
        // those it writes, 9.2.2.2.1), and at time 0 for always_comb only.
        // Not at the initialization, which runs every process, postponed
        // or not, on the initial values: sv_t0 turns true in the first
        // delta cycle of time 0, and the process waits on it.
        std::set<std::string> rd;
        stmtReads(body, rd);
        if (type == vpiAlwaysComb)
          for (const std::string& n : byName) rd.erase(n);
        for (const any* x : m_locals)
          if (const Obj* o = objOf(x)) rd.erase(o->name);
        std::string sens;
        for (const std::string& n : rd) sens += (sens.empty() ? "" : ", ") + n;
        if (type == vpiAlwaysComb)
          sens += (sens.empty() ? "" : ", ") + std::string("sv_t0");
        if (!sens.empty()) {
          m_needT0 = true;
          out += "  postponed process (" + sens +
                 ")\n  begin\n    if sv_t0 then\n" + indented(m_postponed, 2) +
                 "    end if;\n  end process;\n";
        }
        m_postponed.clear();
      }
      m_procVars.clear();
      return out;
    }
    // Clocked: one edge, or one edge and one asynchronous reset tested
    // first.
    if (evs.empty() || evs.size() > 2)
      refuse(p, "clocked process of more than one clock and one reset");
    if (type != vpiAlwaysFF && type != vpiAlways) refuse(p, "process kind");
    auto edgeFn = [&](const Edge& e) {
      return std::string(e.rising ? "rising_edge(" : "falling_edge(") +
             refObj(e.sig).name + ")";
    };
    std::string b;
    if (evs.size() == 1) {
      b += "    if " + edgeFn(evs[0]) + " then\n";
      stmt(body, 3, b, false);
      b += "    end if;\n";
      out += "  process (" + refObj(evs[0].sig).name + ")\n" + locals +
             "  begin\n" + b + "  end process;\n";
      return out;
    }
    // The reset: the edge the first if tests.
    // Of a block, its variables are set first, at each run of the process
    // (their declarations' initializers, the model's first assignments of
    // the block, and the automatic ones left without).
    const any* first = body;
    std::string entry;
    if (body->UhdmType() == uhdmbegin || body->UhdmType() == uhdmnamed_begin) {
      const VectorOfany* ss = body->UhdmType() == uhdmbegin
                                  ? any_cast<const UHDM::begin*>(body)->Stmts()
                                  : any_cast<const named_begin*>(body)->Stmts();
      std::vector<const any*> rest;
      if (ss)
        for (const any* x : *ss) {
          const assignment* as = any_cast<const assignment*>(x);
          if (rest.empty() && as && m_locals.count(as->Lhs()))
            stmt(x, 2, entry, false);
          else
            rest.push_back(x);
        }
      if (rest.size() == 1) {
        first = rest.front();
        if (const auto it = m_localEntry.find(body); it != m_localEntry.end())
          for (size_t i = 0; i < it->second.size();) {
            const size_t n = it->second.find('\n', i);
            entry += "    " + it->second.substr(i, n - i + 1);
            i = n + 1;
          }
      }
    }
    b += entry;
    const if_else* ie = any_cast<const if_else*>(first);
    const if_stmt* is = any_cast<const if_stmt*>(first);
    const any* c = ie ? ie->VpiCondition() : is ? is->VpiCondition() : nullptr;
    int rst = -1;
    for (int k = 0; k < 2 && c; k++)
      if (resetTest(c, evs[k])) rst = k;
    if (rst < 0)
      refuse(p,
             "clocked process whose first statement does not test its "
             "reset");
    const Edge& clk = evs[1 - rst];
    const Edge& r = evs[rst];
    b += "    if " + refObj(r.sig).name + " = '" + (r.rising ? "1" : "0") +
         "' then\n";
    stmt(ie ? ie->VpiStmt() : is->VpiStmt(), 3, b, false);
    b += "    elsif " + edgeFn(clk) + " then\n";
    if (ie)
      stmt(ie->VpiElseStmt(), 3, b, false);
    else
      b += "      null;\n";
    b += "    end if;\n";
    out += "  process (" + refObj(clk.sig).name + ", " + refObj(r.sig).name +
           ")\n" + locals + "  begin\n" + b + "  end process;\n";
    return out;
  }

  // ------------------------------------------------------------- module

  void collectInsts(const module_inst* m) {
    m_elabByDef[std::string(m->VpiDefName())].push_back(m);
    if (m->Modules())
      for (const module_inst* c : *m->Modules()) {
        m_elabInsts[{std::string(m->VpiDefName()), std::string(c->VpiName())}]
            .push_back(c);
        collectInsts(c);
      }
    std::function<void(const VectorOfgen_scope_array*)> scopes =
        [&](const VectorOfgen_scope_array* v) {
          if (v == nullptr) return;
          for (const gen_scope_array* g : *v)
            if (g->Gen_scopes())
              for (const gen_scope* s : *g->Gen_scopes()) {
                if (s->Modules())
                  for (const module_inst* c : *s->Modules()) collectInsts(c);
                scopes(s->Gen_scope_arrays());
              }
        };
    scopes(m->Gen_scope_arrays());
  }

  // The names of the arrays of a module, from its elaborated instances:
  // the definition may hold an array as the net of its element (#4923).
  std::set<std::string> arrayNames(const module_inst* def) {
    std::set<std::string> r;
    auto it = m_elabByDef.find(std::string(def->VpiDefName()));
    if (it == m_elabByDef.end()) refuse(def, "module that is not elaborated");
    const size_t folded = def->Cont_assigns() ? def->Cont_assigns()->size() : 0;
    // The elaborated instances hold a variable's initializer as a net
    // declaration assignment; the definition as the Expr of its net.
    std::set<std::string> foldedInits;
    if (def->Nets())
      for (const nets* n : *def->Nets())
        if (n->Expr()) foldedInits.insert(std::string(n->VpiName()));
    for (const module_inst* m : it->second) {
      if ((m->Primitives() && !m->Primitives()->empty()) ||
          (m->Primitive_arrays() && !m->Primitive_arrays()->empty()))
        refuse(m->Primitives() && !m->Primitives()->empty()
                   ? static_cast<const any*>(m->Primitives()->front())
                   : m->Primitive_arrays()->front(),
               "primitive");
      if (m->Module_arrays() && !m->Module_arrays()->empty())
        refuse(m->Module_arrays()->front(), "array of instances");
      size_t elab = 0;
      if (m->Cont_assigns())
        for (const cont_assign* ca : *m->Cont_assigns()) {
          const any* l = ca->Lhs();
          if (ca->VpiNetDeclAssign() && l &&
              foldedInits.count(std::string(l->VpiName())))
            continue;
          elab++;
        }
      if (elab > folded) {
        // A net declaration assignment the definition does not hold.
        for (const cont_assign* ca : *m->Cont_assigns())
          if (ca->VpiNetDeclAssign()) refuse(ca, "net declaration assignment");
        refuse(def, "continuous assignment the definition does not hold");
      }
      if (m->Array_nets())
        for (const array_net* a : *m->Array_nets())
          r.insert(std::string(a->VpiName()));
      if (m->Variables()) {
        for (const variables* v : *m->Variables()) {
          if (v->UhdmType() == uhdmarray_var) {
            r.insert(std::string(v->VpiName()));
          } else if (v->Expr()) {
            m_elabInits.insert(std::string(v->VpiName()));
          }
        }
      }
      if (m->Nets())
        for (const nets* n : *m->Nets())
          if (const logic_net* ln = any_cast<const logic_net*>(n)) {
            if (ln->VpiNetType() == vpiSupply0 ||
                ln->VpiNetType() == vpiSupply1)
              refuse(n, "supply net");
            const typespec* ts = actualTs(ln->Typespec());
            if (any_cast<const array_typespec*>(ts))
              r.insert(std::string(n->VpiName()));
            const logic_typespec* lt = any_cast<const logic_typespec*>(ts);
            if (ln->VpiSigned() || (lt && lt->VpiSigned()))
              m_elabSigned.insert(std::string(n->VpiName()));
          }
      if (m->Variables())
        for (const variables* v : *m->Variables())
          if (const logic_var* lv = any_cast<const logic_var*>(v)) {
            const logic_typespec* lt =
                any_cast<const logic_typespec*>(actualTs(lv->Typespec()));
            if (lv->VpiSigned() || (lt && lt->VpiSigned()))
              m_elabSigned.insert(std::string(v->VpiName()));
          }
    }
    return r;
  }

  const module_inst* defOf(std::string_view defName) const {
    if (m_design->AllModules())
      for (const module_inst* m : *m_design->AllModules())
        if (m->VpiDefName() == defName) return m;
    return nullptr;
  }

  // Runs f at the parameter values of each elaborated instance of the
  // module (of the instances `elab` of a child in it), its parameters'
  // values set by name; f's results all true.  Of no elaborated
  // instance, at the defaults.
  // The values of the module's parameters at the module instance of an
  // elaborated instance `ei`, and of an instance in a generate block the
  // loop parameters at its scopes (`byName`: the parameters by name).
  void bindAt(const module_inst* ei,
              const std::map<std::string, const any*>& byName) {
    const any* up = ei->VpiParent();
    // Of an instance in a generate block: the genvars of its scopes,
    // the loop parameters of their loops.
    while (up && any_cast<const module_inst*>(up) == nullptr) {
      if (const gen_scope* sc = any_cast<const gen_scope*>(up))
        if (sc->Parameters())
          for (const any* q : *sc->Parameters())
            if (const auto k = m_loopVarByName.find(std::string(q->VpiName()));
                k != m_loopVarByName.end())
              if (const parameter* pq = any_cast<const parameter*>(q)) {
                const std::string_view v = pq->VpiValue();
                const size_t c = v.find(':');
                if (c != std::string_view::npos) try {
                    m_loopBind[k->second] =
                        std::stoll(std::string(v.substr(c + 1)));
                  } catch (...) {
                  }
              }
      up = up->VpiParent();
    }
    const module_inst* pi = any_cast<const module_inst*>(up);
    if (pi && pi->Param_assigns())
      for (const param_assign* pa : *pi->Param_assigns())
        if (pa->Lhs())
          if (const auto b = byName.find(std::string(pa->Lhs()->VpiName()));
              b != byName.end()) {
            int64_t v = 0;
            if (constEval(pa->Rhs(), v)) m_paramValues[b->second] = v;
          }
  }

  std::map<std::string, const any*> paramsByName() const {
    std::map<std::string, const any*> byName;
    for (const auto& [q, v] : m_paramValues)
      if (q) byName[std::string(q->VpiName())] = q;
    return byName;
  }

  template <class F>
  bool atEachParent(const std::vector<const module_inst*>* elab, F f) {
    if (elab == nullptr || elab->empty()) return f(nullptr);
    const std::map<std::string, const any*> byName = paramsByName();
    const auto saved = m_paramValues;
    const auto savedBind = m_loopBind;
    bool ok = true;
    for (const module_inst* ei : *elab) {
      bindAt(ei, byName);
      ok = f(ei) && ok;
      m_paramValues = saved;
      m_loopBind = savedBind;
      if (!ok) break;
    }
    return ok;
  }

  // The generic of an integer parameter `n` of an instance `rm`, of the
  // definition's override `x` (`.D(N + 1)`), in the generics of its
  // module.  Its value at each elaborated instance's parameters of its
  // module is the elaborated value: else the definition does not hold
  // the override (a defparam), refused.
  std::string overrideExpr(const ref_module* rm, const std::string& n,
                           const any* x,
                           const std::vector<const module_inst*>& elab) {
    const std::string e = intex(x);  // refuses what is not an integer
    if (!atEachParent(&elab, [&](const module_inst* ei) {
          int64_t want = 0, got = 0;
          bool found = false;
          if (ei->Param_assigns())
            for (const param_assign* pa : *ei->Param_assigns())
              if (pa->Lhs() && pa->Lhs()->VpiName() == n)
                found = constEval(pa->Rhs(), want);
          return found && constEval(x, got) && got == want;
        }))
      refuse(rm,
             "parameter override that the definition does not hold "
             "(a defparam, or a value the translation does not compute): " +
                 n);
    m_genExprs[n] = x;
    return e;
  }

  // The elaborated instances of an instance `rm` of the generate block
  // of m_genPath, of each scope of the block.  A block of no name is
  // the elaborated `genblk<n>` of its level whose scopes hold an
  // instance of the name: one name of each level, else refused.  None
  // for a block that no instance elaborates.
  std::vector<const module_inst*> genInsts(const ref_module* rm) {
    std::vector<const module_inst*> r;
    if (m_genPath.empty()) return r;
    const auto it = m_elabByDef.find(std::string(m_module->VpiDefName()));
    if (it == m_elabByDef.end()) return r;
    const std::string want(rm->VpiName());
    std::vector<std::set<std::string>> unnamed(m_genPath.size());
    for (const module_inst* m : it->second) {
      std::function<void(const VectorOfgen_scope_array*, size_t)> walk =
          [&](const VectorOfgen_scope_array* a, size_t i) {
            if (a == nullptr) return;
            for (const gen_scope_array* g : *a) {
              std::string n(g->VpiName());
              if (const size_t k = n.find('['); k != std::string::npos)
                n.resize(k);
              const std::string& p = m_genPath[i].first;
              if (p.empty() ? n.rfind("genblk", 0) != 0 : n != p) continue;
              if (g->Gen_scopes() == nullptr) continue;
              for (const gen_scope* sc : *g->Gen_scopes()) {
                if (i + 1 < m_genPath.size()) {
                  walk(sc->Gen_scope_arrays(), i + 1);
                  continue;
                }
                if (sc->Modules())
                  for (const module_inst* c : *sc->Modules())
                    if (c->VpiName() == want &&
                        unitName(c->VpiDefName()) ==
                            unitName(rm->VpiDefName())) {
                      r.push_back(c);
                      // The names of the blocks of no name it is in.
                      const any* up = sc;
                      for (size_t j = m_genPath.size(); j-- > 0;) {
                        while (up &&
                               any_cast<const gen_scope_array*>(up) == nullptr)
                          up = up->VpiParent();
                        if (up == nullptr) break;
                        if (m_genPath[j].first.empty()) {
                          std::string un(up->VpiName());
                          if (const size_t k = un.find('[');
                              k != std::string::npos)
                            un.resize(k);
                          unnamed[j].insert(un);
                        }
                        up = up->VpiParent();
                      }
                    }
              }
            }
          };
      walk(m->Gen_scope_arrays(), 0);
    }
    for (const auto& u : unnamed)
      if (u.size() > 1)
        refuse(rm,
               "instance in generate blocks of no name that are not "
               "told apart: " +
                   want);
    // The branches' scopes are not told apart by name (`genblk1` of each
    // branch of an if, or one label for both): of the instances, those
    // where the conditions of the branches around hold.
    if (m_genConds.empty()) return r;
    std::vector<const module_inst*> kept;
    const std::map<std::string, const any*> byName = paramsByName();
    const auto saved = m_paramValues;
    const auto savedBind = m_loopBind;
    for (const module_inst* c : r) {
      bindAt(c, byName);
      bool in = true;
      for (const auto& [cond, holds] : m_genConds) {
        int64_t v = 0;
        if (!condEval(cond, v)) {
          m_paramValues = saved;
          m_loopBind = savedBind;
          refuse(rm,
                 "instance in a generate branch of a condition whose value "
                 "at an instance is not known: " +
                     want);
        }
        if ((v != 0) != holds) in = false;
      }
      m_paramValues = saved;
      m_loopBind = savedBind;
      if (in) kept.push_back(c);
    }
    return kept;
  }

  // Whether an expression reads a loop parameter (a genvar).
  bool readsLoopVar(const any* e) const {
    std::set<std::string> ks;
    return !loopParams(e, ks) || !ks.empty();
  }

  // `gen`: of an instance in a generate block, its elaborated instances
  // (of the scopes of the block).
  std::string instance(const module_inst* parent, const ref_module* rm,
                       const std::vector<const module_inst*>* gen = nullptr) {
    const module_inst* def = defOf(rm->VpiDefName());
    if (def == nullptr) refuse(rm, "instance of a module that is not known");
    const bool vhdlChild = def->VpiLanguage() == vpiVhdlLanguage;
    // An entity is analysed before its instances: the child's file before
    // the parent's.
    if (!parent->VpiFile().empty() && !def->VpiFile().empty())
      m_unitUses[canonical(parent->VpiFile())].insert(
          canonical(def->VpiFile()));
    std::string out = "  " + vname(rm->VpiName()) + " : entity work." +
                      vname(unitName(rm->VpiDefName())) + "\n";
    m_genExprs.clear();
    // In a module with parameters, a connection's widths are checked at
    // each of its instances' values.
    m_atParents = (parent->Parameters() && !parent->Parameters()->empty()) ||
                  gen != nullptr;
    // The parameter values of the instance: the elaborated instances
    // hold them (the definition's reference keeps none).
    std::map<std::string, std::string> generics;
    auto it = m_elabInsts.find(
        {std::string(parent->VpiDefName()), std::string(rm->VpiName())});
    const std::vector<const module_inst*>* elabOf = gen ? gen
                                                    : it != m_elabInsts.end()
                                                        ? &it->second
                                                        : nullptr;
    // A configuration binds an instance to another module (IEEE 1800-2023
    // 33.4): the elaborated instance is of it, the definition's reference
    // still names the module the source instantiates.
    if (elabOf)
      for (const module_inst* ei : *elabOf)
        if (ei->VpiDefName() != rm->VpiDefName())
          refuse(rm, "instance bound by a configuration to " +
                         std::string(ei->VpiDefName()) + " in place of " +
                         std::string(rm->VpiDefName()) +
                         " (the binding is not translated)");
    std::map<std::string, int64_t> defaults;
    std::set<std::string> untyped;
    // The child's vector parameters: their widths, and their default
    // bits.
    std::map<std::string, std::pair<int64_t, bool>> vecW;
    std::map<std::string, const typespec*> vecTs;
    std::map<std::string, std::string> vecDefault;
    std::map<std::string, int64_t> untypedW;  // of no type: its width
    std::set<std::string> localNames;
    if (def->Param_assigns())
      for (const param_assign* pa : *def->Param_assigns()) {
        int64_t v;
        if (const parameter* p = any_cast<const parameter*>(pa->Lhs())) {
          const typespec* ts = actualTs(p->Typespec());
          // A local parameter is a constant of the architecture, of any
          // type: never a generic of the instance.
          if (p->VpiLocalParam()) {
            localNames.insert(std::string(p->VpiName()));
            continue;
          }
          int64_t un = 0;
          if (untypedVec(p, pa->Rhs(), un)) {
            const std::string raw(p->VpiName());
            vecW[raw] = {un, un == 1};
            untypedW[raw] = un;
            std::string bits;
            if (paramBits(pa->Rhs(), un, bits)) vecDefault[raw] = bits;
            continue;
          }
          if (vecParamType(p, ts)) {
            int64_t l = 0, r = 0, n = 1;
            const bool scalar = !vecBounds(ts, l, r);
            if (!scalar) n = (l > r ? l - r : r - l) + 1;
            const std::string raw(p->VpiName());
            vecW[raw] = {n, scalar};
            vecTs[raw] = ts;
            std::string bits;
            if (typedBits(pa->Rhs(), ts, n, bits)) vecDefault[raw] = bits;
            continue;
          }
        }
        if (pa->Lhs() && constEval(pa->Rhs(), v))
          defaults[std::string(pa->Lhs()->VpiName())] = v;
        // An untyped parameter of a sized default: the definition is
        // refused already.
        if (const parameter* p = any_cast<const parameter*>(pa->Lhs()))
          if (untypedParam(p) && intOnly(pa->Rhs()))
            untyped.insert(std::string(p->VpiName()));
      }
    std::map<std::string, std::set<std::string>> vecSeen;
    // The definition's overrides, by the child's parameter name.
    std::map<std::string, const any*> overrides;
    if (rm->Param_assigns())
      for (const param_assign* pa : *rm->Param_assigns())
        if (pa->Lhs() && pa->Rhs()) {
          // A positional override that the model leaves of no name (in a
          // generate block): its parameter is not known.
          if (pa->Lhs()->VpiName().empty())
            refuse(rm,
                   "positional parameter override of no name in the "
                   "model");
          overrides[std::string(pa->Lhs()->VpiName())] = pa->Rhs();
        }
    if (elabOf) {
      std::map<std::string, std::set<int64_t>> seen;
      for (const module_inst* ei : *elabOf)
        if (ei->Param_assigns())
          for (const param_assign* pa : *ei->Param_assigns()) {
            int64_t v;
            if (pa->Lhs() == nullptr) continue;
            const std::string raw(pa->Lhs()->VpiName());
            if (localNames.count(raw)) continue;
            if (const auto w = vecW.find(raw); w != vecW.end()) {
              // Of no type, the value gives the type: one of another
              // width or sign would change the generic's type.
              if (const auto u = untypedW.find(raw); u != untypedW.end()) {
                const constant* k = any_cast<const constant*>(pa->Rhs());
                if (k == nullptr || unsized(k) || constSigned(k) ||
                    declSize(k) != u->second)
                  refuse(rm,
                         "parameter of no type whose value changes its "
                         "type");
              }
              std::string bits;
              if (!typedBits(pa->Rhs(), vecTs[raw], w->second.first, bits))
                refuse(rm,
                       "parameter value that is not a constant of 0 and 1 "
                       "bits");
              vecSeen[raw].insert(bits);
              continue;
            }
            if (!constEval(pa->Rhs(), v))
              refuse(rm, "parameter value that is not an integer");
            // A parameter with no type takes the type of its value.
            if (untyped.count(std::string(pa->Lhs()->VpiName())))
              if (const constant* k = any_cast<const constant*>(pa->Rhs()))
                if (!unsized(k))
                  refuse(rm, "parameter with no type and a sized value");
            seen[std::string(pa->Lhs()->VpiName())].insert(v);
          }
      // In a module with parameters, an override is the definition's
      // expression (`.D(N + 1)`) of its generics, so that the entity stays
      // generic over them: never one instance's value.
      // In a generate block too: of its loops' parameters.
      const bool parentParams =
          (parent->Parameters() && !parent->Parameters()->empty()) ||
          gen != nullptr;
      for (const auto& [n, vs] : seen) {
        auto d = defaults.find(n);
        if (parentParams) {
          if (const auto f = overrides.find(n); f != overrides.end()) {
            generics[n] = overrideExpr(rm, n, f->second, *elabOf);
            continue;
          }
        }
        if (vs.size() == 1 && d != defaults.end() && *vs.begin() == d->second)
          continue;
        if (parentParams)
          refuse(rm,
                 "parameter whose value at an instance the definition does "
                 "not hold (a defparam, a default of other parameters): " +
                     n);
        if (vs.size() != 1) refuse(rm, "parameter of several values");
        generics[n] = std::to_string(*vs.begin());
      }
      for (const auto& [n, vs] : vecSeen) {
        auto d = vecDefault.find(n);
        // Of the module's generics: their expression, of the generic's
        // width as an assignment to it (a type of no type is its value's:
        // refused).
        if (parentParams)
          if (const auto f = overrides.find(n);
              f != overrides.end() &&
              (readsModuleParam(f->second) || readsLoopVar(f->second))) {
            if (untypedW.count(n))
              refuse(rm,
                     "override of a parameter of no type by an expression "
                     "of parameters: " +
                         n);
            const auto& [w, scalar] = vecW[n];
            generics[n] = scalar ? "sv_bit(" + exTo(f->second, "1") + ")"
                                 : "std_logic_vector(" +
                                       exTo(f->second, std::to_string(w)) + ")";
            m_genExprs[n] = f->second;
            continue;
          }
        if (vs.size() == 1 && d != vecDefault.end() && *vs.begin() == d->second)
          continue;
        if (parentParams && overrides.find(n) == overrides.end())
          refuse(rm,
                 "parameter whose value at an instance the definition does "
                 "not hold (a defparam, a default of other parameters): " +
                     n);
        if (vs.size() != 1) refuse(rm, "parameter of several values");
        generics[n] = bitsLiteral(*vs.begin(), vecW[n].second);
      }
    }
    if (!generics.empty()) {
      std::string g;
      for (const auto& [n, v] : generics)
        g += std::string(g.empty() ? "" : ",\n") + "      " + vname(n) +
             " => " + v;
      out += "    generic map (\n" + g + ")\n";
    }
    // The ports, by name.
    std::map<std::string, const port*> formals;
    std::vector<const port*> order;
    if (def->Ports())
      for (const port* p : *def->Ports()) {
        formals[lower(p->VpiName())] = p;
        order.push_back(p);
      }
    // A connection the definition lost (an empty positional one dropped,
    // a `.name` of no actual) would be lost or moved by the translation:
    // the elaborated instances' connections, formal by formal, against
    // the definition's.  A reference is compared by name.
    auto connName = [](const any* hc) -> std::string {
      if (hc == nullptr) return "";
      // A reference to a constant (a parameter, an enumeration constant)
      // is an expression: the elaborated one is its value.
      if (const ref_obj* r = any_cast<const ref_obj*>(hc);
          r && hc->UhdmType() == uhdmref_obj &&
          any_cast<const parameter*>(r->Actual_group()) == nullptr &&
          any_cast<const enum_const*>(r->Actual_group()) == nullptr)
        return std::string(hc->VpiName());
      return "<expression>";  // the elaborated one may be reduced
    };
    // The shape of an operation: its operators and the names of the
    // objects it reads, a constant (or a part of only constants) as "k",
    // since the elaborated one may be reduced.  An operation of the
    // definition of another shape than the elaborated one's was cut
    // (#4972: `!a && b` kept as `!a`).
    std::function<std::string(const any*)> shape =
        [&](const any* x) -> std::string {
      if (const operation* o = any_cast<const operation*>(x)) {
        std::string r = "op" + std::to_string(o->VpiOpType()) + "(";
        bool allK = true;
        if (o->Operands())
          for (const any* a : *o->Operands()) {
            const std::string t = shape(a);
            allK = allK && t == "k";
            r += t + ",";
          }
        return allK ? "k" : r + ")";
      }
      const std::string n = connName(x);
      return n == "<expression>" ? "k" : n;
    };
    auto opOf = [&](const any* hc) {
      return any_cast<const operation*>(hc) ? shape(hc) : std::string();
    };
    std::map<std::string, std::string> folded;
    std::map<std::string, std::string> foldedOp;
    {
      size_t at = 0;
      if (rm->Ports())
        for (const port* p : *rm->Ports()) {
          std::string fn;
          if (!p->VpiName().empty())
            fn = lower(p->VpiName());
          else if (at < order.size())
            fn = lower(order[at]->VpiName());
          at++;
          if (!fn.empty()) {
            folded[fn] = connName(p->High_conn());
            foldedOp[fn] = opOf(p->High_conn());
          }
        }
    }
    if (elabOf)
      for (const module_inst* ei : *elabOf)
        if (ei->Ports())
          for (const port* ep : *ei->Ports()) {
            const std::string fn = lower(ep->VpiName());
            const std::string en = connName(ep->High_conn());
            const auto fo = folded.find(fn);
            const std::string fv = fo == folded.end() ? "" : fo->second;
            const std::string eo = opOf(ep->High_conn());
            const std::string fop = fo == folded.end() ? "" : foldedOp[fn];
            if (en != fv || (!eo.empty() && !fop.empty() && eo != fop))
              refuse(rm, "connection that the definition does not hold: " +
                             std::string(ep->VpiName()));
          }
    // The module's own input ports: an instance's output may not drive one
    // in VHDL.
    std::set<std::string> parentIns;
    if (parent->Ports())
      for (const port* pp : *parent->Ports())
        if (pp->VpiDirection() == vpiInput)
          parentIns.insert(lower(pp->VpiName()));
    std::string pm;
    size_t pos = 0;
    if (rm->Ports())
      for (const port* p : *rm->Ports()) {
        const port* f = nullptr;
        if (!p->VpiName().empty()) {
          auto fi = formals.find(lower(p->VpiName()));
          if (fi != formals.end()) f = fi->second;
        } else if (pos < order.size()) {
          f = order[pos];
        }
        pos++;
        if (f == nullptr) refuse(p, "connection to a port that is not known");
        if (any_cast<const interface_typespec*>(actualTs(f->Typespec()))) {
          const std::string t = ifcConnect(def, p, f);
          if (!t.empty()) pm += std::string(pm.empty() ? "" : ",\n") + t;
          continue;
        }
        const any* hc = p->High_conn();
        std::string actual;
        // An inout is connected as an output is: to a net or a part of one.
        const bool isInout = f->VpiDirection() == vpiInout;
        const bool isOut = f->VpiDirection() == vpiOutput || isInout;
        // The formal's width, with the defaults of the child.
        const typespec* fts = actualTs(f->Typespec());
        const logic_typespec* flt = any_cast<const logic_typespec*>(fts);
        // A packed structure, union or enumeration: a vector of its bits,
        // of a constant width (packedWidth refuses the others, and a signed
        // one).
        const struct_typespec* fst = any_cast<const struct_typespec*>(fts);
        const union_typespec* fut = any_cast<const union_typespec*>(fts);
        const bool packed = !vhdlChild && ((fst && fst->VpiPacked()) ||
                                           (fut && fut->VpiPacked()) ||
                                           any_cast<const enum_typespec*>(fts));
        const int64_t pw = packed ? packedWidth(fts, p) : 0;
        if (fts != nullptr && flt == nullptr && !packed)
          refuse(p, vhdlChild ? "connection to a VHDL port that is not of "
                                "std_logic or std_logic_vector"
                              : "connection to a port that is not of bits");
        const bool scalar =
            !packed && (flt == nullptr || flt->Ranges() == nullptr ||
                        flt->Ranges()->empty());
        if (hc == nullptr) {
          if (!isOut) refuse(p, "input port left open");
          actual = "open";
        } else if (hc->UhdmType() == uhdmref_obj ||
                   hc->UhdmType() == uhdmbit_select ||
                   hc->UhdmType() == uhdmpart_select ||
                   hc->UhdmType() == uhdmvar_select) {
          if (isOut && parentIns.count(lower(hc->VpiName())))
            refuse(p, "output of an instance connected to an input port");
          if (isInout && !any_cast<const nets*>(varByName(
                             parent, nullptr, std::string(hc->VpiName()))))
            refuse(p, "inout port connected to an object that is not a net");
          if (isInout && parent->Ports())
            for (const port* pp : *parent->Ports())
              if (lower(pp->VpiName()) == lower(hc->VpiName()) &&
                  pp->VpiDirection() != vpiInout)
                refuse(p, "inout port connected to a port that is not inout");
          const Target t = target(hc, false);
          if (t.bit != scalar)
            refuse(p,
                   "connection of a bit to a vector or of a vector to a "
                   "bit");
          // Of the same width at each instance of the module, when an
          // override of its generics sets the port's.
          if (!scalar &&
              !atEachParent(m_atParents ? elabOf : nullptr, [&](auto) {
                int64_t fw = 0, aw = 0;
                if (packed) fw = pw;
                return (packed || formalWidth(def, f, generics, fw)) &&
                       actualWidth(hc, aw) && fw == aw;
              }))
            refuse(p, "connection of another width");
          actual = t.text;
        } else if (!isOut) {
          int64_t fw = 1;
          if (packed) fw = pw;
          if (!scalar && !packed && !formalWidth(def, f, generics, fw))
            refuse(p, "connection to a port of a width that is not known");
          // The width is a literal: one at every instance of the module.
          if (!scalar && !packed &&
              !atEachParent(m_atParents ? elabOf : nullptr, [&](auto) {
                int64_t w = 0;
                return formalWidth(def, f, generics, w) && w == fw;
              }))
            refuse(p,
                   "expression connected to a port whose width an override "
                   "of the module's parameters sets");
          actual =
              scalar ? "sv_bit(" + exTo(hc, "1") + ")"
                     : "std_logic_vector(" + exTo(hc, std::to_string(fw)) + ")";
        } else {
          refuse(p, "output connected to an expression");
        }
        pm += std::string(pm.empty() ? "" : ",\n") + "      " +
              vname(f->VpiName()) + " => " + actual;
      }
    // The objects of the instance that the module reads by a path (of
    // an instance of the module's scope: not one of a generate block of
    // the same name).
    if (const auto it = m_xmrUsed.find(std::string(rm->VpiName()));
        gen == nullptr && it != m_xmrUsed.end())
      for (const auto& [n, sig] : it->second)
        pm += std::string(pm.empty() ? "" : ",\n") + "      sv_xmr_" +
              vname(n) + " => " + sig;
    if (!pm.empty()) out += "    port map (\n" + pm + ")";
    if (out.back() == '\n') out.pop_back();
    return out + ";\n";
  }

  bool formalWidth(const module_inst* def, const port* f,
                   const std::map<std::string, std::string>& generics,
                   int64_t& w) {
    const logic_typespec* lt =
        any_cast<const logic_typespec*>(actualTs(f->Typespec()));
    std::vector<const range*> rs;
    if (lt == nullptr || !packedRanges(lt, rs) || rs.empty()) return false;
    // The child's parameters at the instance's values.
    std::map<const any*, int64_t> saved = m_paramValues;
    std::map<std::string, const parameter*> savedNames = m_paramByName;
    // The overrides of the module's generics at their values, of the
    // module's names.
    std::map<std::string, int64_t> exprValues;
    for (const auto& [n, x] : m_genExprs)
      if (int64_t v = 0; constEval(x, v)) exprValues[n] = v;
    m_paramByName.clear();
    if (def->Param_assigns())
      for (const param_assign* pa : *def->Param_assigns()) {
        int64_t v;
        if (pa->Lhs() == nullptr) continue;
        if (const parameter* pp = any_cast<const parameter*>(pa->Lhs()))
          m_paramByName[std::string(pp->VpiName())] = pp;
        auto g = generics.find(std::string(pa->Lhs()->VpiName()));
        if (g != generics.end() && !g->second.empty() &&
            (g->second[0] == '"' || g->second[0] == '\'')) {
          // A vector's bits.
          const std::string b = g->second.substr(1, g->second.size() - 2);
          if (b.size() <= 62)
            m_paramValues[pa->Lhs()] = std::stoll(b, nullptr, 2);
        } else if (const auto x = m_genExprs.find(
                       g == generics.end() ? std::string() : g->first);
                   x != m_genExprs.end()) {
          // Of an override of the module's generics: at their values (of
          // no value, a range that reads it is not known).
          if (const auto ev = exprValues.find(x->first); ev != exprValues.end())
            m_paramValues[pa->Lhs()] = ev->second;
          else
            m_paramValues.erase(pa->Lhs());
        } else if (g != generics.end())
          m_paramValues[pa->Lhs()] = std::stoll(g->second);
        else if (constEval(pa->Rhs(), v))
          m_paramValues[pa->Lhs()] = v;
      }
    // Of more than one dimension: all its bits.
    bool ok = true;
    w = 1;
    for (const range* rg : rs) {
      int64_t l = 0, r = 0;
      ok =
          ok && constEval(rg->Left_expr(), l) && constEval(rg->Right_expr(), r);
      w *= (l > r ? l - r : r - l) + 1;
    }
    m_paramValues = saved;
    m_paramByName = savedNames;
    return ok;
  }

  bool actualWidth(const any* hc, int64_t& w) {
    if (PSel ps; psel(hc, ps)) {
      const std::string n = ps.bit ? "1" : ps.w;
      if (std::all_of(n.begin(), n.end(), ::isdigit)) {
        w = std::stoll(n);
        return true;
      }
      // Of bounds of generics (`a[N-1:0]`): at their values here.
      if (!any_cast<const part_select*>(hc)) return false;
    }
    if (hc->UhdmType() == uhdmbit_select) {
      w = 1;
      return true;
    }
    if (const part_select* p = any_cast<const part_select*>(hc)) {
      int64_t l, r;
      if (!constEval(p->Left_range(), l) || !constEval(p->Right_range(), r))
        return false;
      w = (l > r ? l - r : r - l) + 1;
      return true;
    }
    const Obj& o = refObj(hc);
    // Of a range of the module's generics: at their values (in a module
    // with parameters, the instance's connection is checked at each of
    // the module's instances).
    if (o.ts && m_atParents) {
      std::vector<const range*> rs;
      if (packedRanges(o.ts, rs) && !rs.empty()) {
        w = 1;
        for (const range* rg : rs) {
          int64_t l = 0, r = 0;
          if (!constEval(rg->Left_expr(), l) || !constEval(rg->Right_expr(), r))
            return false;
          w *= (l > r ? l - r : r - l) + 1;
        }
        return true;
      }
    }
    auto it = m_widths.find(o.name);
    if (it == m_widths.end()) return false;
    w = it->second;
    return true;
  }

  // The VHDL names of the objects a statement reads (indices of its
  // targets included).
  void stmtReads(const any* s, std::set<std::string>& r) {
    if (s == nullptr) return;
    switch (s->UhdmType()) {
      case uhdmassignment: {
        const assignment* a = any_cast<const assignment*>(s);
        reads(a->Rhs(), r);
        // A part of an object: its index, and its other bits, are read.
        if (a->Lhs() && a->Lhs()->UhdmType() != uhdmref_obj) reads(a->Lhs(), r);
        return;
      }
      case uhdmbegin:
        if (const auto* v = any_cast<const begin*>(s)->Stmts())
          for (const any* x : *v) stmtReads(x, r);
        return;
      case uhdmnamed_begin:
        if (const auto* v = any_cast<const named_begin*>(s)->Stmts())
          for (const any* x : *v) stmtReads(x, r);
        return;
      case uhdmif_stmt:
        reads(any_cast<const if_stmt*>(s)->VpiCondition(), r);
        stmtReads(any_cast<const if_stmt*>(s)->VpiStmt(), r);
        return;
      case uhdmif_else:
        reads(any_cast<const if_else*>(s)->VpiCondition(), r);
        stmtReads(any_cast<const if_else*>(s)->VpiStmt(), r);
        stmtReads(any_cast<const if_else*>(s)->VpiElseStmt(), r);
        return;
      case uhdmcase_stmt: {
        const case_stmt* c = any_cast<const case_stmt*>(s);
        reads(c->VpiCondition(), r);
        if (c->Case_items())
          for (const case_item* ci : *c->Case_items()) {
            if (ci->VpiExprs())
              for (const any* x : *ci->VpiExprs()) reads(x, r);
            stmtReads(ci->Stmt(), r);
          }
        return;
      }
      case uhdmreturn_stmt:
        reads(any_cast<const return_stmt*>(s)->VpiCondition(), r);
        return;
      case uhdmimmediate_assert:
        reads(any_cast<const immediate_assert*>(s)->Expr(), r);
        return;
      case uhdmfor_stmt:
        stmtReads(any_cast<const for_stmt*>(s)->VpiStmt(), r);
        return;
      case uhdmfunc_call:
      case uhdmtask_call:
        if (const auto* v = any_cast<const tf_call*>(s)->Tf_call_args())
          for (const any* x : *v) reads(x, r);
        return;
      default:
        return;
    }
  }

  // Whether the range of a vector type reads no parameter of the module.
  bool fixedBounds(const typespec* ts) const {
    if (intTypeWidth(ts)) return true;
    std::vector<const range*> rs;
    if (!packedRanges(ts, rs) || rs.empty()) return false;
    return std::none_of(rs.begin(), rs.end(), [&](const range* rg) {
      return readsModuleParam(rg->Left_expr()) ||
             readsModuleParam(rg->Right_expr());
    });
  }

  // A variable of bits: logic, bit, or of an integer type.
  static bool bitsVar(const any* v) {
    switch (v->UhdmType()) {
      case uhdmlogic_var:
      case uhdmbit_var:
      case uhdmint_var:
      case uhdminteger_var:
      case uhdmbyte_var:
      case uhdmshort_int_var:
      case uhdmlong_int_var:
        return true;
      default:
        return false;
    }
  }

  // The function of a call the definition leaves unbound (of a generate
  // block, or out of a process): of the generate blocks around it, else
  // of the module when no generate block of an instance has a function of
  // its name.
  const Fn* fnByName(const func_call* fc) {
    const std::string n(fc->VpiName());
    for (auto it = m_genFnScopes.rbegin(); it != m_genFnScopes.rend(); ++it)
      if (const auto f = it->find(n); f != it->end()) {
        if (f->second == nullptr)
          refuse(fc, "call of a function of a for generate block: " + n);
        return f->second;
      }
    if (m_genFnNames.count(n))
      refuse(fc, "call of a function of a generate block from out of it: " + n);
    for (const auto& [k, f] : m_fns)
      if (f.raw == n && f.decl && extKey(f.decl).empty() &&
          f.decl->VpiParent() == m_module)
        return &f;
    return nullptr;
  }

  // The elaborated generate scopes at a path of block names from the
  // module (`[i]` of a for generate dropped), of each instance: of a for
  // generate, one per iteration.
  std::vector<std::vector<const gen_scope*>> genScopes(
      const std::vector<std::pair<std::string, bool>>& path) const {
    std::vector<std::vector<const gen_scope*>> r;
    const auto it = m_elabByDef.find(std::string(m_module->VpiDefName()));
    if (it == m_elabByDef.end() || path.empty()) return r;
    for (const module_inst* m : it->second) {
      std::vector<const gen_scope*> v;
      std::function<void(const VectorOfgen_scope_array*, size_t)> walk =
          [&](const VectorOfgen_scope_array* a, size_t i) {
            if (a == nullptr) return;
            for (const gen_scope_array* g : *a) {
              std::string n(g->VpiName());
              if (const size_t k = n.find('['); k != std::string::npos)
                n.resize(k);
              if (n != path[i].first || g->Gen_scopes() == nullptr) continue;
              for (const gen_scope* sc : *g->Gen_scopes()) {
                if (i + 1 < path.size())
                  walk(sc->Gen_scope_arrays(), i + 1);
                else
                  v.push_back(sc);
              }
            }
          };
      walk(m->Gen_scope_arrays(), 0);
      r.push_back(v);
    }
    return r;
  }

  // The functions of the elaborated generate scopes at a path, of each
  // instance.
  std::vector<std::vector<const task_func*>> genScopeFns(
      const std::vector<std::pair<std::string, bool>>& path) const {
    std::vector<std::vector<const task_func*>> r;
    for (const auto& scs : genScopes(path)) {
      std::vector<const task_func*> v;
      for (const gen_scope* sc : scs)
        if (sc->Task_funcs())
          for (const task_func* f : *sc->Task_funcs()) v.push_back(f);
      r.push_back(v);
    }
    return r;
  }

  // A parameter of the module that an instance may set (or a local
  // parameter of its value) that the text of a function names; empty if
  // none.
  std::string namedParam(const any* f) const {
    std::set<std::string> ps;
    if (m_module->Param_assigns())
      for (const param_assign* pa : *m_module->Param_assigns())
        if (const parameter* p = any_cast<const parameter*>(pa->Lhs()))
          if (!p->VpiLocalParam() || readsModuleParam(pa->Rhs()))
            ps.insert(std::string(p->VpiName()));
    if (ps.empty()) return "";
    std::ifstream in{std::filesystem::path(std::string(f->VpiFile()))};
    std::string line;
    for (uint32_t n = 1; std::getline(in, line); n++) {
      if (n < f->VpiLineNo()) continue;
      if (n > f->VpiEndLineNo()) break;
      for (size_t i = 0; i < line.size();) {
        if (std::isalpha(static_cast<unsigned char>(line[i])) ||
            line[i] == '_') {
          size_t j = i;
          while (j < line.size() &&
                 (std::isalnum(static_cast<unsigned char>(line[j])) ||
                  line[j] == '_' || line[j] == '$'))
            j++;
          if (const std::string w = line.substr(i, j - i); ps.count(w))
            return w;
          i = j;
        } else {
          i++;
        }
      }
    }
    return "";
  }

  // The names of the functions of every generate scope of the module's
  // instances.
  void collectGenFnNames(const module_inst* def) {
    m_genFnNames.clear();
    const auto it = m_elabByDef.find(std::string(def->VpiDefName()));
    if (it == m_elabByDef.end()) return;
    std::function<void(const VectorOfgen_scope_array*)> walk =
        [&](const VectorOfgen_scope_array* a) {
          if (a == nullptr) return;
          for (const gen_scope_array* g : *a)
            if (g->Gen_scopes())
              for (const gen_scope* sc : *g->Gen_scopes()) {
                if (sc->Task_funcs())
                  for (const task_func* f : *sc->Task_funcs())
                    m_genFnNames.insert(std::string(f->VpiName()));
                walk(sc->Gen_scope_arrays());
              }
        };
    for (const module_inst* m : it->second) walk(m->Gen_scope_arrays());
  }

  // The function a call calls: one of the module's, or of a package or of
  // `$unit` (its translation's, by its qualified name).
  const Fn& fnOf(const func_call* fc) {
    const Fn* f = nullptr;
    if (const auto it = m_fns.find(fc->Function()); it != m_fns.end())
      f = &it->second;
    else if (fc->Function() == nullptr)
      f = fnByName(fc);
    if (f == nullptr) f = extFn(fc);
    if (f == nullptr || f->task)
      refuse(fc, "call of a function that is not of the module");
    const size_t n = fc->Tf_call_args() ? fc->Tf_call_args()->size() : 0;
    if (n != f->args.size())
      refuse(fc, "call with arguments left to their defaults");
    return *f;
  }

  // ------------------------------------- packages and `$unit` functions

  // A package's translation, or its refusal.
  struct PkgOut {
    std::string text;
    bool refused = false;
    Refusal r;
    std::vector<Note> notes;  // its functions left out
  };

  // Of a function of a package, `<package>::<name>`; of `$unit`,
  // `$unit::<name>`; else empty (of a module).
  static std::string extKey(const task_func* f) {
    if (f == nullptr) return "";
    const any* p = f->VpiParent();
    const std::string n(f->VpiName());
    if (const package* pk = any_cast<const package*>(p))
      return std::string(pk->VpiName()) + "::" + n;
    if (p && p->UhdmType() == uhdmdesign) return "$unit::" + n;
    return "";
  }

  // The translation of the function a call calls of a package or of
  // `$unit`; null if it is of neither.
  const Fn* extFn(const func_call* fc) {
    const task_func* f = any_cast<const task_func*>(fc->Function());
    const std::string key = extKey(f);
    if (key.empty()) return nullptr;
    if (const auto r = m_extRefused.find(key); r != m_extRefused.end())
      refuse(fc, "call of a function of a package that is not translated (" +
                     r->second + ")");
    const auto it = m_extFns.find(key);
    if (it == m_extFns.end()) return nullptr;
    if (const auto u = m_unitFileOf.find(key); u != m_unitFileOf.end()) {
      // Of `$unit`: its file is analysed before the caller's.
      if (m_module == nullptr)
        refuse(fc, "call from a package of a function outside a module");
      m_unitUses[canonical(m_module->VpiFile())].insert(u->second);
    }
    return &it->second;
  }

  static std::filesystem::path canonical(std::string_view f) {
    std::error_code ec;
    return std::filesystem::weakly_canonical(std::filesystem::path(f), ec);
  }

  // The functions declared outside any module, by file.
  std::map<std::filesystem::path, std::vector<const task_func*>> unitFns()
      const {
    std::map<std::filesystem::path, std::vector<const task_func*>> r;
    if (m_design->Task_funcs())
      for (const task_func* f : *m_design->Task_funcs())
        r[canonical(f->VpiFile())].push_back(f);
    return r;
  }

  // The packages of SystemVerilog, of a file.
  bool svPackage(const package* p) const {
    return p->VpiName() != "builtin" && !p->VpiFile().empty() &&
           p->VpiLanguage() != vpiVhdlLanguage;
  }

  // The writers of the variables of packages, across the design.  A
  // package variable is a VHDL package signal: one SystemVerilog object,
  // as the signal is one VHDL object.  It is written by one continuous
  // assignment or clocked process of a module of one instance (a VHDL
  // signal of more drivers resolves them, where SystemVerilog's last
  // write wins), or set at time 0 by one initial process of constant
  // assignments (its value is the signal's initial value), and else not
  // translated.
  // The variables of a package (a `logic` one the model holds as a net).
  static std::vector<const any*> pkgObjs(const package* p) {
    std::vector<const any*> v;
    if (p->Variables())
      for (const variables* x : *p->Variables()) v.push_back(x);
    if (p->Nets())
      for (const nets* x : *p->Nets()) v.push_back(x);
    return v;
  }

  // Whether a package variable is of bits (not a structure, an array).
  static bool pkgBits(const any* v) {
    const variables* va = any_cast<const variables*>(v);
    const nets* ne = any_cast<const nets*>(v);
    if (va ? !bitsVar(v) : (ne == nullptr || v->UhdmType() != uhdmlogic_net))
      return false;
    const typespec* ts = actualTs(va ? va->Typespec() : ne->Typespec());
    return !(ts && (any_cast<const struct_typespec*>(ts) ||
                    any_cast<const union_typespec*>(ts) ||
                    any_cast<const enum_typespec*>(ts) ||
                    any_cast<const array_typespec*>(ts)));
  }

  void pkgVarWriters() {
    std::set<const any*> vars;
    std::map<std::string, const any*>& byFull = m_pkgVarByFull;
    if (m_design->AllPackages())
      for (const package* p : *m_design->AllPackages())
        if (svPackage(p))
          for (const any* v : pkgObjs(p)) {
            vars.insert(v);
            m_pkgVarCanon[v] = v;
            if (!pkgBits(v))
              m_pkgVarRefused[v] = "a package variable that is not of bits";
            byFull[std::string(p->VpiName()) +
                   "::" + std::string(v->VpiName())] = v;
          }
    // The elaborated packages' copies: references bind to them.
    if (m_design->TopPackages())
      for (const package* p : *m_design->TopPackages())
        for (const any* v : pkgObjs(p))
          if (const auto it = byFull.find(std::string(p->VpiName()) +
                                          "::" + std::string(v->VpiName()));
              it != byFull.end())
            m_pkgVarCanon[v] = it->second;
    auto canon = [&](const any* o) -> const any* {
      const any* c = pkgVarOf(o);
      return c ? c : o;
    };
    if (vars.empty() || m_design->AllModules() == nullptr) return;
    std::map<const any*, int> writers;
    std::map<const any*, std::string> initOf;
    auto lhsObj = [&](const any* lhs) -> const any* {
      if (const hier_path* hp = any_cast<const hier_path*>(lhs))
        if (hp->Path_elems() && !hp->Path_elems()->empty())
          lhs = hp->Path_elems()->front();
      if (const ref_obj* r = any_cast<const ref_obj*>(lhs))
        return r->Actual_group();
      return selectActual(lhs);
    };
    for (const module_inst* m : *m_design->AllModules()) {
      const auto e = m_elabByDef.find(std::string(m->VpiDefName()));
      const int insts =
          e == m_elabByDef.end() ? 0 : static_cast<int>(e->second.size());
      if (m->Cont_assigns())
        for (const cont_assign* ca : *m->Cont_assigns())
          if (const any* o = canon(lhsObj(ca->Lhs())); o && vars.count(o))
            writers[o] += std::max(insts, 1);
      if (m->Process() == nullptr) continue;
      for (const process_stmt* ps : *m->Process()) {
        std::set<const any*> w;
        const initial* in = any_cast<const initial*>(ps);
        const any* body = nullptr;
        if (in)
          body = in->Stmt();
        else if (const always* al = any_cast<const always*>(ps))
          body = al->Stmt();
        try {
          written(body, w);
        } catch (const Refusal&) {
          continue;
        }
        for (const any* ow : w) {
          const any* o = canon(ow);
          if (!vars.count(o)) continue;
          if (in) {
            initOf[o] = initialValue(in, o, insts);
            writers[o] += 1;
            continue;
          }
          const always* al = any_cast<const always*>(ps);
          if (al->VpiAlwaysType() == vpiAlwaysComb || !clockedBody(al))
            m_pkgVarRefused[o] =
                "a package variable a combinational process writes";
          writers[o] += std::max(insts, 1);
        }
      }
    }
    for (const auto& [o, n] : writers) {
      if (n > 1)
        m_pkgVarRefused.emplace(o,
                                "a package variable of more than one "
                                "writer, or of a module of more than "
                                "one instance");
      else if (const auto it = initOf.find(o);
               it != initOf.end() && it->second.empty())
        m_pkgVarRefused.emplace(o,
                                "a package variable an initial process "
                                "writes but not of constants");
      else if (it != initOf.end())
        m_pkgInitText[o] = it->second;
    }
  }

  // Whether a process is clocked: of an event control of edges.
  static bool clockedBody(const always* al) {
    const event_control* ec = any_cast<const event_control*>(al->Stmt());
    if (ec == nullptr) return false;
    const operation* op = any_cast<const operation*>(ec->VpiCondition());
    if (op == nullptr) return false;
    return edgeOnly(op);
  }

  // The value an initial process gives an object at time 0: of a body of
  // assignments of constants to it, the last; empty if not.
  std::string initialValue(const initial* in, const any* o, int insts) {
    if (insts != 1) return "";
    std::vector<const any*> ss;
    const any* b = in->Stmt();
    if (const UHDM::begin* bg = any_cast<const UHDM::begin*>(b)) {
      if (bg->Stmts()) ss.assign(bg->Stmts()->begin(), bg->Stmts()->end());
    } else if (b) {
      ss.push_back(b);
    }
    std::string v;
    for (const any* x : ss) {
      const assignment* a = any_cast<const assignment*>(x);
      if (a == nullptr) return "";
      const ref_obj* r = any_cast<const ref_obj*>(a->Lhs());
      if (r == nullptr || pkgVarOf(r->Actual_group()) != o) continue;
      int64_t k = 0;
      if (!constEval(a->Rhs(), k)) return "";
      v = std::to_string(k);
    }
    return v;
  }

  // Translates every package and the `$unit` functions of each file, once:
  // a call is translated by the names of its function's translation.
  void preparePackages() {
    if (m_pkgsDone) return;
    m_pkgsDone = true;
    std::set<std::string> defs;  // the entities, lower case
    if (m_design->AllModules())
      for (const module_inst* m : *m_design->AllModules())
        defs.insert(lower(vname(unitName(m->VpiDefName()))));
    pkgVarWriters();
    if (m_design->AllPackages())
      for (const package* p : *m_design->AllPackages()) {
        if (!svPackage(p)) continue;
        std::vector<const task_func*> fs;
        if (p->Task_funcs())
          for (const task_func* f : *p->Task_funcs())
            if (f->VpiParent() == p) fs.push_back(f);
        scopePackage(p, std::string(p->VpiName()), p->Param_assigns(), fs,
                     defs);
      }
    for (const auto& [file, fs] : unitFns()) {
      for (const task_func* f : fs) m_unitFileOf[extKey(f)] = file;
      scopePackage(fs.front(), file.stem().string() + "_unit", nullptr, fs,
                   defs);
    }
  }

  // A package of VHDL `name` of the functions `fs` and the parameters
  // `pas` of a package: its text, or its refusal, kept for its unit; its
  // functions' translations kept for their calls.
  //
  // A function that is not translated is left out, noted; a call of it is
  // refused.  A refusal of no function of the package is the package's.
  void scopePackage(const any* unit, const std::string& name,
                    const VectorOfparam_assign* pas,
                    std::vector<const task_func*> fs,
                    const std::set<std::string>& defs) {
    PkgOut& o = m_pkgOut[unit];
    std::vector<std::pair<const task_func*, std::string>> left;
    // A package of variables is translated of no function too.
    const package* pk = any_cast<const package*>(unit);
    bool vars = false;
    if (pk)
      for (const any* v : pkgObjs(pk)) vars = vars || !m_pkgVarRefused.count(v);
    const bool hasVars = vars;
    while (!fs.empty() || vars) {
      vars = false;
      std::map<std::string, Fn> done;
      try {
        scopePackageOnce(unit, name, pas, fs, defs, o, done, left);
        for (auto& [k, fn] : done) m_extFns[k] = fn;
        break;
      } catch (const Refusal& r) {
        const task_func* bad = nullptr;
        for (const any* x = r.at; x && bad == nullptr; x = x->VpiParent())
          for (const task_func* f : fs)
            if (x == f) bad = f;
        if (bad == nullptr) {
          o.refused = true;
          o.r = r;
          for (const task_func* f : fs) m_extRefused[extKey(f)] = r.what;
          break;
        }
        m_extRefused[extKey(bad)] = r.what;
        left.emplace_back(bad, r.what);
        o.notes.push_back(
            {bad,
             std::string(any_cast<const function*>(bad) ? "function" : "task") +
                 " " + std::string(bad->VpiName()) + " not translated (" +
                 r.what + "): a call of it is refused"});
        fs.erase(std::find(fs.begin(), fs.end(), bad));
        vars = hasVars;
      }
    }
    // Of no function translated: the comments alone.
    if (fs.empty() && !o.refused && o.text.empty())
      for (const auto& [f, why] : byLine(left)) o.text += leftOut(f, why);
    resetState();
  }

  using LeftOut = std::vector<std::pair<const task_func*, std::string>>;
  static LeftOut byLine(LeftOut v) {
    std::stable_sort(v.begin(), v.end(), [](const auto& a, const auto& b) {
      return a.first->VpiLineNo() < b.first->VpiLineNo();
    });
    return v;
  }
  static std::string leftOut(const task_func* f, const std::string& why) {
    return "-- sv2vhd: function " + std::string(f->VpiName()) +
           " not translated (" + why + ") at " +
           std::filesystem::path(std::string(f->VpiFile()))
               .filename()
               .string() +
           ":" + std::to_string(f->VpiLineNo()) + "\n";
  }

  void scopePackageOnce(
      const any* unit, const std::string& name, const VectorOfparam_assign* pas,
      const std::vector<const task_func*>& fs,
      const std::set<std::string>& defs, PkgOut& o,
      std::map<std::string, Fn>& done,
      const std::vector<std::pair<const task_func*, std::string>>& left) {
    {
      try {
        const std::string pn = vname(name);
        if (defs.count(lower(pn)))
          refuse(unit, "package of the name of a module: " + name);
        for (const task_func* f : fs)
          if (m_extFns.count(extKey(f)) || m_extRefused.count(extKey(f)))
            refuse(f, "function declared twice outside a module: " +
                          std::string(f->VpiName()));
        resetState();
        m_loopOnly = loopOnlyVars(nullptr, &fs);
        std::set<std::string> names;
        auto declare = [&](const any* at, const std::string& n) {
          if (!names.insert(lower(n)).second)
            refuse(at,
                   "two names that differ only in case, or a name declared "
                   "twice: " +
                       n);
        };
        // Its parameters: constants (of a value that is not an integer or
        // of bits: left to the uses, each refused).
        std::string consts;
        if (pas)
          for (const param_assign* pa : *pas) {
            const parameter* p = any_cast<const parameter*>(pa->Lhs());
            if (p == nullptr) continue;
            const typespec* ts = actualTs(p->Typespec());
            int64_t un = 0;
            try {
              if (vecParamType(p, ts) || untypedVec(p, pa->Rhs(), un)) {
                consts += "  constant " +
                          vecParam(pa, p, un ? nullptr : ts, un, declare) +
                          ";\n";
                m_pkgConsts.insert(vname(p->VpiName()));
                continue;
              }
              if (ts && !any_cast<const int_typespec*>(ts) &&
                  !any_cast<const integer_typespec*>(ts))
                continue;
              if (untypedParam(p) && !intOnly(pa->Rhs())) continue;
              int64_t v;
              if (!constEval(pa->Rhs(), v) || v < INT32_MIN || v > INT32_MAX)
                continue;
              const std::string text = "  constant " + vname(p->VpiName()) +
                                       " : integer := " + intex(pa->Rhs()) +
                                       ";\n";
              m_paramValues[p] = v;
              m_paramByName[std::string(p->VpiName())] = p;
              declare(p, std::string(p->VpiName()));
              consts += text;
            } catch (const Refusal&) {
              m_vecParams.erase(p);
            }
          }
        std::string decls;
        // Its variables: signals (of bits; else, as of more writers,
        // their uses refused).
        std::string sigs;
        std::map<const any*, PkgVar> pvs;
        if (const package* pk = any_cast<const package*>(unit))
          for (const any* v : pkgObjs(pk)) {
            if (m_pkgVarRefused.count(v)) continue;
            const variables* va = any_cast<const variables*>(v);
            const nets* ne = any_cast<const nets*>(v);
            const typespec* ts = actualTs(va ? va->Typespec() : ne->Typespec());
            const expr* vinit = va ? va->Expr() : nullptr;
            if ((va ? !bitsVar(v) : v->UhdmType() != uhdmlogic_net) ||
                (ts && (any_cast<const struct_typespec*>(ts) ||
                        any_cast<const union_typespec*>(ts) ||
                        any_cast<const enum_typespec*>(ts) ||
                        any_cast<const array_typespec*>(ts)))) {
              m_pkgVarRefused[v] = "a package variable that is not of bits";
              continue;
            }
            try {
              const std::string raw(v->VpiName());
              declare(v, raw);
              const std::string n = vname(raw);
              Shape sh;
              const std::string t = vhdlType(ts, v, sh, n);
              std::string iv;
              Target tg;
              tg.text = n;
              tg.width = sh.k == Shape::Bit ? "1" : std::to_string(widthOf(ts));
              tg.bit = sh.k == Shape::Bit;
              tg.ts = ts;
              const auto ini = m_pkgInitText.find(v);
              if (vinit && ini != m_pkgInitText.end())
                refuse(v,
                       "package variable of an initializer that an "
                       "initial process writes");
              if (vinit) {
                std::set<std::string> rd;
                reads(vinit, rd);
                if (!rd.empty())
                  refuse(vinit, "initializer that reads a signal");
                iv = " := " + value(tg, vinit);
              } else if (ini != m_pkgInitText.end()) {
                std::string bits;
                if (!valueBits("INT:" + ini->second, widthOf(ts), bits))
                  refuse(v,
                         "package variable of an initial value that is "
                         "not of bits");
                iv = " := " + bitsLiteral(bits, sh.k == Shape::Bit);
              } else if (twoState(ts)) {
                iv = sh.k == Shape::Bit ? " := '0'" : " := (others => '0')";
              }
              sigs += "  signal ";
              sigs += n;
              sigs += " : ";
              sigs += t;
              sigs += iv;
              sigs += ";\n";
              PkgVar pv;
              pv.type = t;
              pv.obj.name = n;
              pv.obj.sh = sh;
              pv.obj.ts = ts;
              pv.obj.sgn = objSigned(v, ts);
              pvs[v] = pv;
            } catch (const Refusal& r) {
              m_pkgVarRefused[v] = r.what;
            }
          }
        decls += sigs;
        // A function left out: a comment where it was, before the next
        // function translated (else at the end of the body).
        std::map<const task_func*, std::string> before;
        std::string after;
        for (const auto& [f, why] : byLine(left)) {
          const std::string c = "  " + leftOut(f, why);
          const task_func* next = nullptr;
          for (const task_func* g : fs)
            if (g->VpiLineNo() > f->VpiLineNo() &&
                (next == nullptr || g->VpiLineNo() < next->VpiLineNo()))
              next = g;
          (next ? before[next] : after) += c;
        }
        const std::string bodies =
            functions(fs, declare, &decls, &before) + after;
        std::string helpers;
        for (const auto& [n, text] : m_helpers) helpers += text;
        o.text =
            "library ieee;\nuse ieee.std_logic_1164.all;\n"
            "use ieee.numeric_std.all;\nuse work.sv2vhd_pkg.all;\n\n"
            "package " +
            pn + " is\n" + consts + decls + "end package " + pn +
            ";\n\npackage body " + pn + " is\n" + helpers + bodies +
            "end package body " + pn + ";\n";
        // A call outside the package: its names qualified.
        const std::string q = "work." + pn + ".";
        auto qual = [&](std::string& w) {
          if (!w.empty() && !std::isdigit(static_cast<unsigned char>(w[0])))
            w = q + w;
        };
        for (const task_func* f : fs) {
          Fn fn = m_fns.at(f);
          fn.name = q + fn.name;
          qual(fn.res.sh.width);
          for (Obj& a : fn.args) qual(a.sh.width);
          done[extKey(f)] = fn;
        }
        for (auto& [v, pv] : pvs) {
          pv.obj.name = q + pv.obj.name;
          if (pv.obj.sh.k == Shape::Vec)
            pv.obj.sh.width = pv.obj.name + "'length";
          m_pkgVars[v] = pv;
        }
      } catch (const std::exception& e) {
        refuse(unit, std::string("construct of an unexpected form (") +
                         e.what() + ")");
      }
    }
  }

  // `f(a, b)`: each argument is assigned to its formal (sized by it).
  std::string call(const func_call* fc) {
    const Fn& f = fnOf(fc);
    std::string t = f.name;
    if (f.args.empty()) return t;
    t += "(";
    for (size_t i = 0; i < f.args.size(); i++) {
      Target a;
      a.text = f.args[i].name;
      a.width = f.args[i].sh.width;
      a.bit = f.args[i].sh.k != Shape::Vec;
      t += (i ? ", " : "") + value(a, fc->Tf_call_args()->at(i));
    }
    return t + ")";
  }

  // The functions of a module, as pure VHDL functions of its architecture:
  // a subtype of each vector result and argument (whose 'length sizes a
  // call), the declarations, then the bodies.  The objects of a function
  // are named `<function>_<name>`, its result `<function>_res`.  Of a
  // static function the variables start at X each call, as of an
  // automatic one: refused when they have an initial value.
  template <typename Declare>
  std::string functions(
      const std::vector<const task_func*>& fs, Declare& declare,
      std::string* decls = nullptr,
      const std::map<const task_func*, std::string>* before = nullptr) {
    if (fs.empty()) return "";
    std::string types, protos, bodies;
    std::map<const task_func*, std::set<std::string>> names;
    std::map<const task_func*, std::string> heads, vars;
    std::map<const task_func*, std::vector<std::pair<Obj, const any*>>> initsOf;
    std::map<const task_func*, std::set<std::string>> staticOf;
    for (const task_func* f : fs) {
      const std::string raw(f->VpiName());
      const function* fu = any_cast<const function*>(f);
      // A void function: a procedure, as a task.
      if (fu && fu->Return() == nullptr) fu = nullptr;
      const char* what = any_cast<const function*>(f) ? "function" : "task";
      Fn fn;
      fn.decl = f;
      fn.task = fu == nullptr;
      fn.raw = raw;
      fn.name = vname(raw);
      declare(f, raw);
      std::set<std::string>& own = names[f];
      // A vector object of the function: its subtype `<f>_<n>_t`, whose
      // 'length is its width.
      auto object = [&](const any* o, const typespec* ts, const std::string& n,
                        std::string& type) {
        if (ts && (any_cast<const array_typespec*>(ts) ||
                   any_cast<const struct_typespec*>(ts) ||
                   any_cast<const union_typespec*>(ts) ||
                   any_cast<const enum_typespec*>(ts)))
          refuse(o,
                 std::string(what) + " object that is not a bit or a vector");
        Shape sh;
        std::string sv = raw;
        sv += '_';
        sv += n;
        const std::string vn = vname(sv);
        declare(o, sv);
        const std::string t = vhdlType(ts, o, sh, vn);
        if (sh.k == Shape::Vec) {
          const std::string st = vname(sv + "_t");
          declare(o, sv + "_t");
          types += "  subtype ";
          types += st;
          types += " is ";
          types += t;
          types += ";\n";
          sh.width = st + "'length";
          // Of constant bounds that no parameter of the module sets: a
          // literal width (folded into its context's).
          if (int64_t l = 0, r = 0; vecBounds(ts, l, r) && fixedBounds(ts))
            sh.width = std::to_string((l > r ? l - r : r - l) + 1);
          type = st;
        } else {
          type = t;
        }
        addObj(o, vn, sh, type, ts, false);
        own.insert(vn);
        fn.byName[n] = m_objs[o];
        return m_objs[o];
      };
      std::string resType;
      const typespec* rts = nullptr;
      if (fu) {
        const variables* rv = any_cast<const variables*>(fu->Return());
        if (rv == nullptr) refuse(f, "function of no result");
        if (!bitsVar(rv)) refuse(rv, "function result that is not of bits");
        rts = actualTs(rv->Typespec());
        fn.res = object(rv, rts, "res", resType);
        m_objs[f] = fn.res;  // `f = ...;` assigns the result
        if (!f->VpiAutomatic()) staticOf[f].insert(fn.res.name);
      }
      std::vector<std::pair<Obj, const any*>>& inits = initsOf[f];
      std::string head = std::string(fu ? "function " : "procedure ") + fn.name;
      std::string formals;
      if (f->Io_decls())
        for (const io_decl* io : *f->Io_decls()) {
          const bool out = io->VpiDirection() == vpiOutput;
          if (io->VpiDirection() != vpiInput && !(out && !fu))
            refuse(io, std::string(what) +
                           " argument that is not an input or an output");
          if (io->Expr())
            refuse(io, std::string(what) + " argument with a default");
          std::string t;
          const Obj& a = object(io, actualTs(io->Typespec()),
                                std::string(io->VpiName()), t);
          fn.args.push_back(a);
          fn.outs.push_back(out);
          formals += std::string(formals.empty() ? "" : "; ") + a.name + " : " +
                     (fu    ? ""
                      : out ? "out "
                            : "in ") +
                     t;
        }
      if (!formals.empty()) head += "(" + formals + ")";
      std::string v;
      if (fu) {
        head += " return " + resType;
        v = "    variable " + fn.res.name + " : " + resType +
            (twoState(rts) ? (fn.res.sh.k == Shape::Vec ? " := (others => '0')"
                                                        : " := '0'")
                           : "") +
            ";\n";
      }
      if (f->Variables())
        for (const variables* lv : *f->Variables()) {
          if (m_loopOnly.count(lv)) continue;  // a loop parameter
          if (!bitsVar(lv))
            refuse(lv, std::string(what) + " variable that is not of bits");
          // A static variable keeps its value from call to call, a VHDL
          // variable of a subprogram does not: of an automatic subroutine
          // (where it is declared `static`) it is refused.  Of a static
          // one it starts at X at each call (written before it is read,
          // as a function's temporaries are); its initializer, evaluated
          // once, is refused.  Of an automatic variable the initializer
          // is evaluated at each call, as of a VHDL variable.
          if (!lv->VpiAutomatic() && f->VpiAutomatic())
            refuse(lv, std::string("static variable of an automatic ") + what);
          if (lv->Expr() && !lv->VpiAutomatic())
            refuse(lv, std::string("variable of a static ") + what +
                           " with an initial value");
          std::string t;
          const typespec* lts = actualTs(lv->Typespec());
          const Obj o = object(lv, lts, std::string(lv->VpiName()), t);
          if (!lv->VpiAutomatic()) staticOf[f].insert(o.name);
          std::string init;
          if (lv->Expr()) {
            inits.emplace_back(o, lv->Expr());
          } else if (twoState(lts)) {
            init = o.sh.k == Shape::Vec ? " := (others => '0')" : " := '0'";
          }
          v += "    variable ";
          v += o.name;
          v += " : ";
          v += t;
          v += init;
          v += ";\n";
        }
      heads[f] = head;
      vars[f] = v;
      protos += "  " + head + ";\n";
      m_fns[f] = fn;
    }
    for (const task_func* f : fs) {
      const Fn& fn = m_fns.at(f);
      m_fnCur = &fn;
      m_fnNames = names[f];
      std::string b;
      try {
        for (const auto& [o, e] : initsOf[f]) {
          Target t;
          t.text = o.name;
          t.width = o.sh.width;
          t.bit = o.sh.k != Shape::Vec;
          t.ts = o.ts;
          b += "    " + o.name + " := " + value(t, e) + ";\n";
        }
        // A static variable read before a whole assignment writes it would
        // read its value of the call before.
        if (std::set<std::string>& st = staticOf[f]; !st.empty()) {
          std::vector<const any*> top;
          if (const begin* bg = any_cast<const begin*>(f->Stmt())) {
            if (bg->Stmts())
              top.assign(bg->Stmts()->begin(), bg->Stmts()->end());
          } else if (f->Stmt()) {
            top.push_back(f->Stmt());
          }
          for (const any* x : top) {
            if (st.empty()) break;
            std::set<std::string> rd;
            stmtReads(x, rd);
            for (const std::string& n : rd)
              if (st.count(n))
                refuse(x, "static variable read before it is written");
            const assignment* a = any_cast<const assignment*>(x);
            if (a && a->Lhs() && a->Lhs()->UhdmType() == uhdmref_obj)
              st.erase(refObj(a->Lhs()).name);
          }
        }
        stmt(f->Stmt(), 2, b, true);
      } catch (...) {
        m_fnCur = nullptr;
        m_fnNames.clear();
        throw;
      }
      m_fnCur = nullptr;
      m_fnNames.clear();
      // An input argument is a constant of the VHDL subprogram: the
      // SystemVerilog one, a variable, is not written.
      auto assigns = [&](const std::string& n) {
        for (size_t p = 0; p < b.size();) {
          size_t q = b.find_first_not_of(' ', p);
          if (q != std::string::npos && b.compare(q, n.size(), n) == 0 &&
              (b.compare(q + n.size(), 1, "(") == 0 ||
               b.compare(q + n.size(), 3, " :=") == 0))
            return true;
          p = b.find('\n', p);
          if (p == std::string::npos) break;
          p++;
        }
        return false;
      };
      for (size_t i = 0; i < fn.args.size(); i++)
        if (!fn.outs[i] && assigns(fn.args[i].name))
          refuse(f->Io_decls()->at(i),
                 std::string("assignment to an input argument of a ") +
                     (fn.task ? "task" : "function") + ": " +
                     std::string(f->Io_decls()->at(i)->VpiName()));
      if (before)
        if (const auto it = before->find(f); it != before->end())
          bodies += it->second;
      if (fn.task) {
        if (b.empty()) b = "    null;\n";
        bodies += "  " + heads[f] + " is\n" + vars[f] + "  begin\n" + b +
                  "  end procedure;\n";
        continue;
      }
      const std::string ret = "    return " + fn.res.name + ";\n";
      if (b.size() < ret.size() ||
          b.compare(b.size() - ret.size(), ret.size(), ret) != 0)
        b += ret;
      bodies += "  " + heads[f] + " is\n" + vars[f] + "  begin\n" + b +
                "  end function;\n";
    }
    if (decls) {
      *decls = types + protos;
      return bodies;
    }
    return types + protos + bodies;
  }

  void resetState() {
    m_needT0 = false;
    m_pkgParamDecls.clear();
    m_genHoist.clear();
    m_xmrUsed.clear();
    m_hoistDecls.clear();
    m_genRanges.clear();
    m_genLoopVars.clear();
    m_objs.clear();
    m_types.clear();
    m_downto.clear();
    m_bounds.clear();
    m_helpers.clear();
    m_helperOf.clear();
    m_widths.clear();
    m_netOfName.clear();
    m_paramValues.clear();
    m_paramByName.clear();
    m_vecParams.clear();
    m_unitInts.clear();
    m_objByName.clear();
    m_keyByName.clear();
    m_fns.clear();
    m_fnNames.clear();
    m_fnCur = nullptr;
    m_loopVars.clear();
    m_loopVarByName.clear();
    m_loopCount = 0;
    m_loopRange.clear();
    m_loopUnsigned.clear();
    m_module = nullptr;
    m_genCount = 0;
    m_genParams.clear();
    m_genNamed.clear();
    m_genUnnamed.clear();
    m_loopOnly.clear();
    m_ifcs.clear();
    m_ifcChildWrites.clear();
    m_ifcFlat.clear();
    m_elabInits.clear();
    m_elabSigned.clear();
    m_pkgConsts.clear();
  }

  // The objects an expression's references are bound to: of its operands,
  // not of the objects they name.
  static void exprReads(const any* e, std::set<const any*>& out) {
    if (e == nullptr) return;
    if (const ref_obj* r = any_cast<const ref_obj*>(e)) {
      if (r->Actual_group()) out.insert(r->Actual_group());
    } else if (const operation* o = any_cast<const operation*>(e)) {
      if (o->Operands())
        for (const any* x : *o->Operands()) exprReads(x, out);
    }
  }

  // The `$unit` parameters a module reads (and those their values read),
  // in the order of their declarations.
  std::vector<const param_assign*> unitParams(
      const module_inst* m, std::set<const any*>& portReads) const {
    std::vector<const param_assign*> v;
    if (m_design->Param_assigns() == nullptr) return v;
    // One of the name of a parameter of the module is the module's.
    std::set<std::string_view> own;
    if (m->Param_assigns())
      for (const param_assign* pa : *m->Param_assigns())
        if (pa->Lhs()) own.insert(pa->Lhs()->VpiName());
    std::map<const any*, const param_assign*> unit;
    for (const param_assign* pa : *m_design->Param_assigns())
      if (pa->Lhs() && !own.count(pa->Lhs()->VpiName())) unit[pa->Lhs()] = pa;
    if (unit.empty()) return v;
    struct Scan : public UhdmListener {
      std::set<const any*> read;
      void enterRef_obj(const ref_obj* r) final {
        if (r->Actual_group()) read.insert(r->Actual_group());
      }
    };
    Scan scan;
    scan.listenAny(m);
    // Of the ports' types, the bounds (a typespec's listener would reach
    // its module).
    std::function<void(const typespec*)> bounds = [&](const typespec* ts) {
      const VectorOfrange* rs = nullptr;
      if (const logic_typespec* t = any_cast<const logic_typespec*>(ts))
        rs = t->Ranges();
      else if (const bit_typespec* t = any_cast<const bit_typespec*>(ts))
        rs = t->Ranges();
      else if (const int_typespec* t = any_cast<const int_typespec*>(ts))
        rs = t->Ranges();
      else if (const array_typespec* t = any_cast<const array_typespec*>(ts)) {
        rs = t->Ranges();
        if (const typespec* et = actualTs(t->Elem_typespec())) bounds(et);
      }
      if (rs)
        for (const range* rg : *rs) {
          exprReads(rg->Left_expr(), portReads);
          exprReads(rg->Right_expr(), portReads);
        }
    };
    if (m->Ports())
      for (const port* pt : *m->Ports())
        if (const typespec* ts = actualTs(pt->Typespec())) bounds(ts);
    std::set<const any*> used;
    std::vector<const any*> todo;
    for (const any* x : scan.read)
      if (unit.count(x)) todo.push_back(x);
    while (!todo.empty()) {
      const any* x = todo.back();
      todo.pop_back();
      if (!used.insert(x).second) continue;
      std::set<const any*> rd;
      exprReads(unit[x]->Rhs(), rd);
      for (const any* y : rd)
        if (unit.count(y) && !used.count(y)) todo.push_back(y);
    }
    for (const param_assign* pa : *m_design->Param_assigns())
      if (used.count(pa->Lhs())) v.push_back(pa);
    return v;
  }

  std::string module_(const module_inst* m) {
    resetState();
    m_module = m;
    for (const auto& [c, v] : m_pkgVarCanon)
      if (const auto it = m_pkgVars.find(v); it != m_pkgVars.end())
        addObj(c, it->second.obj.name, it->second.obj.sh, it->second.type,
               it->second.obj.ts, false);
    m_loopOnly = loopOnlyVars(m);
    const std::string ent = vname(unitName(m->VpiDefName()));
    if (m->Gen_scope_arrays() && !m->Gen_scope_arrays()->empty())
      refuse(m, "generate");
    if (m->Interfaces() && !m->Interfaces()->empty()) refuse(m, "interface");
    if (m->Array_nets() && !m->Array_nets()->empty())
      refuse(m->Array_nets()->front(), "array");
    if (m->Primitives() && !m->Primitives()->empty())
      refuse(m->Primitives()->front(), "gate primitive");
    if (m->Def_params() && !m->Def_params()->empty())
      refuse(m->Def_params()->front(), "defparam");
    m_elabInits.clear();
    m_elabSigned.clear();
    collectGenFnNames(m);
    const std::set<std::string> arrays = arrayNames(m);
    std::set<std::string> names;  // lower case: VHDL does not tell case
    m_archNames = &names;
    struct ArchNames {
      const std::set<std::string>** p;
      ~ArchNames() { *p = nullptr; }
    } archNames{&m_archNames};
    auto declare = [&](const any* at, const std::string& n) {
      if (!names.insert(lower(n)).second)
        refuse(at,
               "two names that differ only in case, or a name declared "
               "twice: " +
                   n);
    };
    // Parameters: generics; local parameters and the `$unit` parameters
    // the module reads: constants.
    std::string gens, consts;
    std::set<const any*> portReads;
    std::vector<const param_assign*> pas = unitParams(m, portReads);
    const size_t nUnit = pas.size();
    if (m->Param_assigns())
      pas.insert(pas.end(), m->Param_assigns()->begin(),
                 m->Param_assigns()->end());
    for (size_t i = 0; i < pas.size(); i++) {
      const param_assign* pa = pas[i];
      const bool local = i < nUnit;
      const parameter* p = any_cast<const parameter*>(pa->Lhs());
      if (p == nullptr) refuse(pa, "parameter that is not a value");
      const typespec* ts = actualTs(p->Typespec());
      int64_t un = 0;
      if (vecParamType(p, ts) || untypedVec(p, pa->Rhs(), un)) {
        if (local && portReads.count(p))
          refuse(p, "`$unit` parameter of a vector type in a port declaration");
        const std::string text =
            vecParam(pa, p, un ? nullptr : ts, un, declare);
        if (local || p->VpiLocalParam())
          consts += "  constant " + text + ";\n";
        else
          gens += std::string(gens.empty() ? "" : ";\n") + "    " + text;
        continue;
      }
      if (ts && !any_cast<const int_typespec*>(ts) &&
          !any_cast<const integer_typespec*>(ts))
        refuse(p, "parameter that is not an integer");
      // A parameter with no type has the type of its value: a sized
      // value is not a 32-bit integer.
      if (untypedParam(p) && !intOnly(pa->Rhs()))
        refuse(p, "parameter with no type and a sized value");
      int64_t v;
      // Of a literal, an `int` holds its two-state value in 32 bits.
      const constant* lit = any_cast<const constant*>(pa->Rhs());
      const bool twoState = lit && any_cast<const int_typespec*>(ts);
      if (twoState ? !twoStateInt(lit, tsSigned(ts), v)
                   : !constEval(pa->Rhs(), v))
        refuse(p, "parameter whose value is not an integer");
      if (v < INT32_MIN || v > INT32_MAX) refuse(p, "parameter beyond 32 bits");
      m_paramValues[p] = v;
      m_paramByName[std::string(p->VpiName())] = p;
      if (local) {
        m_unitInts.insert(p);
        continue;
      }
      declare(p, std::string(p->VpiName()));
      const std::string text =
          vname(p->VpiName()) +
          " : integer := " + (twoState ? std::to_string(v) : intex(pa->Rhs()));
      if (local || p->VpiLocalParam())
        consts += "  constant " + text + ";\n";
      else
        gens += std::string(gens.empty() ? "" : ";\n") + "    " + text;
    }
    // An unpacked array of one dimension of constant bounds: its element
    // subtype and array type declared in `decls`; returns the type's name
    // and marks the object an array.
    auto arrayType = [&](const any* o, const array_typespec* at,
                         const std::string& raw, Shape& sh, std::string& decls,
                         bool inPackage = false) {
      if (at->Ranges() == nullptr || at->Ranges()->size() != 1)
        refuse(o, "array of more than one dimension");
      const typespec* et = actualTs(at->Elem_typespec());
      if (any_cast<const array_typespec*>(et))
        refuse(o, "array of more than one dimension");
      const range* rg = at->Ranges()->front();
      int64_t l = 0, r = 0;
      if (!constEval(rg->Left_expr(), l) || !constEval(rg->Right_expr(), r))
        refuse(o, "array of bounds that are not constant");
      // The package's types are fixed: an entity with generics could be
      // instantiated with others.
      auto literal = [](const range* g) {
        return g->Left_expr() && g->Left_expr()->UhdmType() == uhdmconstant &&
               g->Right_expr() && g->Right_expr()->UhdmType() == uhdmconstant;
      };
      if (inPackage && !gens.empty() && !literal(rg))
        refuse(o, "array port whose bounds depend on a parameter");
      if (l < 0 || r < 0) refuse(o, "array with a negative bound");
      const std::string n = vname(raw);
      const std::string tn = vname(raw + "_type");
      const std::string en = vname(raw + "_elem");
      declare(o, raw + "_type");
      declare(o, raw + "_elem");
      std::string et_ = vhdlType(et, o, sh, n);
      if (sh.k == Shape::Vec) sh.width = std::to_string(widthOf(et));
      // A package sees no constant or generic of the module: the bounds of
      // its element are literals.
      if (inPackage && sh.k == Shape::Vec) {
        const logic_typespec* lt = any_cast<const logic_typespec*>(et);
        int64_t el = 0, er = 0;
        if (lt == nullptr || lt->Ranges() == nullptr ||
            lt->Ranges()->size() != 1 ||
            !constEval(lt->Ranges()->front()->Left_expr(), el) ||
            !constEval(lt->Ranges()->front()->Right_expr(), er))
          refuse(o,
                 "array port of an element of bounds that are not "
                 "constant");
        if (!gens.empty() && !literal(lt->Ranges()->front()))
          refuse(o, "array port whose bounds depend on a parameter");
        et_ = "std_logic_vector(" + std::to_string(el) +
              (el >= er ? " downto " : " to ") + std::to_string(er) + ")";
      }
      decls += "  subtype " + en + " is " + et_ + ";\n";
      decls += "  type " + tn + " is array (" + std::to_string(l) +
               (l >= r ? " downto " : " to ") + std::to_string(r) + ") of " +
               en + ";\n";
      addObj(o, n, sh, tn, nullptr);
      for (Obj* ob : {&m_objs[o], &m_objByName[raw]}) {
        ob->isArray = true;
        ob->lo = std::min(l, r);
        ob->hi = std::max(l, r);
        ob->elemTs = et;
      }
      return tn;
    };
    // The values the initial processes give.
    initials(m);
    // Ports.  The types of the array ports are in a package of their own:
    // an entity cannot use the types its architecture declares.
    std::string ports, portTypes;
    std::vector<ZPort> zPorts;
    if (m->Ports())
      for (const port* p : *m->Ports()) {
        if (any_cast<const interface_typespec*>(actualTs(p->Typespec()))) {
          const std::string t = ifcPort(p, names);
          if (!ports.empty() && !t.empty()) ports += ";\n";
          ports += t;
          continue;
        }
        const std::string n = vname(p->VpiName());
        const array_typespec* pat =
            any_cast<const array_typespec*>(actualTs(p->Typespec()));
        if (arrays.count(std::string(p->VpiName())) && pat == nullptr)
          refuse(p, "array port");
        if (m_elabInits.count(std::string(p->VpiName())) ||
            p->High_conn() != nullptr)
          refuse(p, "port with a default or an initial value");
        // `.a(x)`, `.a({x, y})`: a port of another name than its net's (or
        // of no net); VHDL ports are their objects.
        if (const any* lc = p->Low_conn()) {
          std::string_view ln = lc->VpiName();
          if (const ref_obj* r = any_cast<const ref_obj*>(lc))
            if (ln.empty() && r->Actual_group())
              ln = r->Actual_group()->VpiName();
          if ((lc->UhdmType() != uhdmref_obj && !any_cast<const nets*>(lc) &&
               !any_cast<const variables*>(lc)) ||
              (!ln.empty() && ln != p->VpiName()))
            refuse(p, "port whose expression is not its own name");
        }
        declare(p, std::string(p->VpiName()));
        std::string mode;
        switch (p->VpiDirection()) {
          case vpiInput:
            mode = "in";
            break;
          case vpiOutput:
            mode = "out";
            break;
          case vpiInout:
            // Of a net: a resolved std_logic, read and driven as the
            // SystemVerilog wire is.
            if (!any_cast<const nets*>(
                    varByName(m, nullptr, std::string(p->VpiName()))))
              refuse(p, "inout port that is not a net");
            mode = "inout";
            break;
          default:
            refuse(p, "inout port");
        }
        Shape sh;
        const typespec* ts = actualTs(p->Typespec());
        if (std::vector<const range*> rs; packedRanges(ts, rs))
          for (const range* rg : rs)
            if (readsLocalParam(rg->Left_expr()) ||
                readsLocalParam(rg->Right_expr()))
              refuse(p, "port whose range reads a local parameter");
        if (!ports.empty()) ports += ";\n";
        ports.append("    ").append(n).append(" : ").append(mode).append(" ");
        const auto ini = m_inits.find(std::string(p->VpiName()));
        if (pat) {
          ports +=
              arrayType(p, pat, std::string(p->VpiName()), sh, portTypes, true);
          if (ini != m_inits.end())
            ports +=
                " := " + initValue(ini->second, actualTs(pat->Elem_typespec()),
                                   sh.k == Shape::Bit, pat);
        } else {
          const std::string t = vhdlType(ts, p, sh, n);
          ports += t;
          if (ini != m_inits.end())
            ports += " := " +
                     initValue(ini->second, ts, sh.k == Shape::Bit, nullptr);
          else if (mode == "out" && twoState(ts))
            ports += sh.k == Shape::Bit ? " := '0'" : " := (others => '0')";
          else if (mode == "out" && undrivenNet(m, p)) {
            zPorts.push_back({"\x01" + std::to_string(zPorts.size()) + "\x01",
                              std::string(p->VpiName()), sh.k == Shape::Bit});
            ports += zPorts.back().mark;
          }
          addObj(p, n, sh, t, ts);
        }
        if (const ref_obj* lc = any_cast<const ref_obj*>(p->Low_conn()))
          if (lc->Actual_group()) m_objs[lc->Actual_group()] = m_objs[p];
      }
    // Interface instances: signals of their members.
    std::string ifcSigs;
    if (m->Ref_modules())
      for (const ref_module* rm : *m->Ref_modules())
        if (defOf(rm->VpiDefName()) == nullptr)
          if (const interface_inst* d = ifcDef(rm->VpiDefName()))
            ifcSigs += ifcInstance(rm, d, names);
    // Nets and variables.
    std::string sigs = ifcSigs;
    // An object whose initializer calls a function is declared after the
    // functions (a VHDL function is called once its body is elaborated).
    std::vector<std::tuple<const any*, const typespec*, const expr*>> late;
    bool fnsDone = false;
    auto sig = [&](const any* o, const typespec* ts, const expr* init) {
      if (!fnsDone && hasCall(init)) {
        late.emplace_back(o, ts, init);
        return;
      }
      const std::string raw(o->VpiName());
      const array_typespec* at = any_cast<const array_typespec*>(ts);
      // The definition holds an array as an array_typespec (#4923); an
      // array it lost the dimension of stays a refusal.
      if (arrays.count(raw) && at == nullptr) refuse(o, "array");
      if (init == nullptr && m_elabInits.count(raw))
        refuse(o, "variable initializer that the definition does not hold");
      if (m_netOfName.count(lower(raw))) return;  // a port's net
      if (m_ifcFlat.count(lower(raw)))
        refuse(o, "flattened interface member of a name declared elsewhere: " +
                      raw);
      for (const auto& [k, ob] : m_objs)
        if (lower(ob.name) == lower(vname(raw))) return;
      declare(o, raw);
      Shape sh;
      const std::string n = vname(raw);
      const auto ini = m_inits.find(raw);
      if (ini != m_inits.end() && init)
        refuse(o, "variable of an initializer that an initial process sets");
      if (at) {
        if (init) refuse(o, "array with an initial value");
        const std::string tn = arrayType(o, at, raw, sh, sigs);
        std::string iv;
        if (ini != m_inits.end())
          iv = " := " + initValue(ini->second, actualTs(at->Elem_typespec()),
                                  sh.k == Shape::Bit, at);
        sigs += "  signal " + n + " : " + tn + iv + ";\n";
        return;
      }
      const std::string t = vhdlType(ts, o, sh, n);
      std::string iv;
      if (init) {
        Obj tmp;
        tmp.name = n;
        tmp.sh = sh;
        m_objs[o] = tmp;
        Target tg;
        tg.text = n;
        tg.width = sh.k == Shape::Bit ? "1" : std::to_string(widthOf(ts));
        tg.bit = sh.k == Shape::Bit;
        tg.ts = ts;
        // A declaration's initializer is a value at time 0: of a signal,
        // the simulations and the synthesis read it apart.
        std::set<std::string> rd;
        reads(init, rd);
        if (!rd.empty()) refuse(init, "initializer that reads a signal");
        iv = " := " + value(tg, init);
      }
      if (ini != m_inits.end())
        iv = " := " + initValue(ini->second, ts, sh.k == Shape::Bit, nullptr);
      if (iv.empty() && twoState(ts))
        iv = sh.k == Shape::Bit ? " := '0'" : " := (others => '0')";
      sigs += "  signal " + n + " : " + t + iv + ";\n";
      addObj(o, n, sh, t, ts);
    };
    if (m->Ports())
      for (const port* p : *m->Ports())
        if (const ref_obj* lc = any_cast<const ref_obj*>(p->Low_conn()))
          if (lc->Actual_group()) m_netOfName[lower(p->VpiName())] = p;
    if (m->Nets())
      for (const nets* n : *m->Nets()) {
        if (m_loopOnly.count(n)) continue;  // a loop parameter
        // The net of an interface port or instance's name: flattened.
        if (m_ifcs.count(std::string(n->VpiName()))) continue;
        if (n->UhdmType() != uhdmlogic_net)
          refuse(n, "net that is not of bits");
        if (m_netOfName.count(lower(n->VpiName()))) {
          m_objs[n] = m_objs[m_netOfName[lower(n->VpiName())]];
          continue;
        }
        sig(n, actualTs(n->Typespec()), n->Expr());
      }
    if (m->Variables())
      for (const variables* v : *m->Variables()) {
        if (m_loopOnly.count(v)) continue;  // a loop parameter
        if (v->UhdmType() != uhdmlogic_var &&
            !(v->UhdmType() == uhdmarray_var &&
              any_cast<const array_typespec*>(actualTs(v->Typespec()))))
          refuse(v, "variable that is not of bits");
        if (m_netOfName.count(lower(v->VpiName()))) {
          if (v->Expr()) refuse(v, "output port with an initial value");
          m_objs[v] = m_objs[m_netOfName[lower(v->VpiName())]];
          continue;
        }
        sig(v, actualTs(v->Typespec()), v->Expr());
      }
    // Functions: pure functions of the architecture.
    // A function of a package or of `$unit` (an imported one, too) is of
    // its package's translation.
    std::vector<const task_func*> ownFs;
    if (m->Task_funcs())
      for (const task_func* tf : *m->Task_funcs())
        if (extKey(tf).empty()) ownFs.push_back(tf);
    const std::string fns = functions(ownFs, declare);
    fnsDone = true;
    std::string lateSigs;
    if (!late.empty()) {
      std::string early = std::move(sigs);
      sigs.clear();
      for (const auto& [o, ts, init] : late) sig(o, ts, init);
      lateSigs = std::move(sigs);
      sigs = std::move(early);
    }
    // Statements.
    std::string body;
    std::map<const any*, int> drivers;
    planShared(m);
    // The nets of generate blocks that the module names by their path
    // (`gb[1].x`): signals of the architecture, of the block's alias.
    // The generate statements first, so that their types are known.
    genHoists(m, names);
    std::string genText;
    if (m->Gen_stmts())
      for (const any* g : *m->Gen_stmts()) {
        if (g->UhdmType() != uhdmgen_region) {
          genText += genStmt(g, 1, drivers, false, names);
          continue;
        }
        // A region: its items in place (a declaration in it would be the
        // module's).
        std::string decls, items;
        genItems(g, 1, drivers, false, names, decls, items);
        if (!decls.empty()) refuse(g, "declaration in a generate region");
        genText += items;
      }
    for (const auto& [k, h] : m_genHoist)
      if (h.type.empty())
        refuse(h.at,
               "reference to a net that its generate block does not "
               "declare: " +
                   k);
    if (m->Cont_assigns())
      for (const cont_assign* ca : *m->Cont_assigns())
        body += contAssign(ca, drivers);
    if (m->Process())
      for (const process_stmt* p : *m->Process())
        body += driverProcess(p, drivers);
    body += genText;
    checkGenScopes(m);
    if (m->Ref_modules())
      for (const ref_module* rm : *m->Ref_modules())
        if (!m_ifcs.count(std::string(rm->VpiName())) ||
            defOf(rm->VpiDefName()) != nullptr)
          body += instance(m, rm);
    for (const ZPort& z : zPorts) {
      std::string d;
      if (!zDriven(m, z, drivers))
        d = z.bit ? " := 'Z'" : " := (others => 'Z')";
      ports.replace(ports.find(z.mark), z.mark.size(), d);
    }
    // A shared object: of no writer but those planShared saw (none in a
    // generate scope).
    for (const any* x : m_shared)
      if (drivers[x] != m_writerCount[x])
        refuse(x,
               "signal written by two processes or by a process and "
               "a continuous assignment");
    ifcCheckWrites(drivers);
    // The objects that a module reads by a path through an instance of
    // this one: output ports of their values.
    if (const auto xs = m_xmrs.find(std::string(m->VpiDefName()));
        xs != m_xmrs.end())
      for (const auto& [n, ts] : xs->second) {
        const auto o = m_objByName.find(n);
        if (o == m_objByName.end() || o->second.isArray)
          refuse(m,
                 "object that a module reads by a path through an "
                 "instance that is not a signal: " +
                     n);
        const std::string pn = "sv_xmr_" + o->second.name;
        if (names.count(lower(pn)))
          refuse(m, "object of the name of the translation's " + pn);
        if (!ports.empty()) ports += ";\n";
        ports += "    " + pn + " : out " + m_types.at(o->second.name);
        body += "  " + pn + " <= " + o->second.name + ";\n";
      }
    std::string out =
        "library ieee;\nuse ieee.std_logic_1164.all;\n"
        "use ieee.numeric_std.all;\nuse work.sv2vhd_pkg.all;\n\n";
    if (!portTypes.empty()) {
      const std::string pkg =
          vname(std::string(unitName(m->VpiDefName())) + "_types");
      out += "package " + pkg + " is\n" + portTypes + "end package " + pkg +
             ";\n\nlibrary ieee;\nuse ieee.std_logic_1164.all;\n"
             "use ieee.numeric_std.all;\nuse work.sv2vhd_pkg.all;\nuse work." +
             pkg + ".all;\n\n";
    }
    out += "entity " + ent + " is\n";
    if (!gens.empty()) out += "  generic (\n" + gens + ");\n";
    if (!ports.empty()) out += "  port (\n" + ports + ");\n";
    out += "end entity " + ent + ";\n\n";
    std::string helpers;
    for (const auto& [n, text] : m_helpers) helpers += text;
    // The module's, and its generate blocks' of its elaborated instances
    // (the definition's generate statements do not hold them), once each.
    std::map<std::tuple<std::string, int, int>, const any*> found;
    auto drop = [&](const VectorOfany* as) {
      if (as)
        for (const any* a : *as)
          found.emplace(std::make_tuple(std::string(a->VpiFile()),
                                        a->VpiLineNo(), a->VpiColumnNo()),
                        a);
    };
    drop(m->Assertions());
    std::function<void(const VectorOfgen_scope_array*)> scopes =
        [&](const VectorOfgen_scope_array* v) {
          if (v)
            for (const gen_scope_array* ga : *v)
              if (ga->Gen_scopes())
                for (const gen_scope* sc : *ga->Gen_scopes()) {
                  drop(sc->Assertions());
                  scopes(sc->Gen_scope_arrays());
                }
        };
    if (const auto it = m_elabByDef.find(std::string(m->VpiDefName()));
        it != m_elabByDef.end())
      for (const module_inst* e : it->second) scopes(e->Gen_scope_arrays());
    std::string dropped;
    for (const auto& [k, a] : found) dropped += dropAssertion(a, 1);
    if (m_needT0) {
      for (const auto& [k, o] : m_objs)
        if (lower(o.name) == "sv_t0")
          refuse(k, "object of the name of the translation's sv_t0");
      sigs += "  signal sv_t0 : boolean := false;\n";
      dropped = "  sv_t0 <= true;\n" + dropped;
    }
    out += "architecture sv of " + ent + " is\n" + consts + m_pkgParamDecls +
           sigs + m_hoistDecls + helpers + fns + lateSigs + "begin\n" +
           dropped + body + "end architecture sv;\n";
    return out;
  }

  int64_t widthOf(const typespec* ts) {
    if (any_cast<const struct_typespec*>(ts) ||
        any_cast<const union_typespec*>(ts) ||
        any_cast<const enum_typespec*>(ts))
      return packedWidth(ts, ts);
    if (const int64_t w = intTypeWidth(ts)) return w;
    std::vector<const range*> rs;
    packedRanges(ts, rs);
    if (rs.empty()) return 1;
    // Of more than one dimension: all its bits.
    int64_t w = 1;
    for (const range* rg : rs) {
      int64_t l, r;
      if (!constEval(rg->Left_expr(), l) || !constEval(rg->Right_expr(), r))
        return -1;
      w *= (l > r ? l - r : r - l) + 1;
    }
    return w;
  }

  // Whether an object is signed: its type, its declaration, or an
  // elaborated instance of it (the folded model may lose it).
  bool objSigned(const any* o, const typespec* ts) const {
    if (tsSigned(ts)) return true;
    if (const nets* n = any_cast<const nets*>(o))
      if (n->VpiSigned()) return true;
    if (const variables* v = any_cast<const variables*>(o))
      if (v->VpiSigned()) return true;
    if (const port* p = any_cast<const port*>(o))
      if (const ref_obj* lc = any_cast<const ref_obj*>(p->Low_conn()))
        if (lc->Actual_group() && objSigned(lc->Actual_group(), nullptr))
          return true;
    return m_elabSigned.count(std::string(o->VpiName())) != 0;
  }

  void addObj(const any* o, const std::string& n, const Shape& sh,
              const std::string& t, const typespec* ts, bool byName = true) {
    Obj ob;
    ob.name = n;
    ob.sh = sh;
    ob.ts = ts;
    ob.sgn = objSigned(o, ts);
    if (ts && sh.k == Shape::Vec) ob.dims = pdims(ts, o);
    m_objs[o] = ob;
    if (byName) {
      m_objByName[std::string(o->VpiName())] = ob;
      m_keyByName[std::string(o->VpiName())] = o;
    }
    m_types[n] = t;
    int64_t l, r;
    if (sh.k == Shape::Vec && ts && vecBounds(ts, l, r)) {
      m_downto[n] = l >= r;
      m_widths[n] = (l > r ? l - r : r - l) + 1;
      m_bounds[n] = {std::min(l, r), std::max(l, r)};
    } else if (sh.k != Shape::Vec) {
      m_widths[n] = 1;
    }
  }

  const design* m_design;
  std::map<std::pair<std::string, std::string>, std::vector<const module_inst*>>
      m_elabInsts;
  std::map<std::string, std::vector<const module_inst*>> m_elabByDef;
  std::set<std::string> m_elabInits;
  std::map<std::string, Init> m_inits;
  std::set<const process_stmt*> m_initDone;
  std::set<const process_stmt*> m_initProcs;  // run once (initialText)
  std::set<std::string> m_elabSigned;
  std::map<const any*, Obj> m_objs;
  std::map<std::string, std::string> m_types;
  std::map<std::string, bool> m_downto;
  // The constant bounds of a vector, low and high.
  std::map<std::string, std::pair<int64_t, int64_t>> m_bounds;
  // Functions of the architecture the expressions call, by name.
  std::map<std::string, std::string> m_helpers;
  std::map<std::string, std::string> m_helperOf;  // by signal, sign, width
  std::map<std::string, int64_t> m_widths;
  std::map<std::string, const any*> m_netOfName;
  std::map<const any*, int64_t> m_paramValues;
  // Of the module: the objects of writers of disjoint static bits, and of
  // each object written, its writers.
  std::set<const any*> m_shared;
  // Of the objects of several writers, some of them of static bits, not
  // shared: why, the refusal.
  std::map<const any*, std::string> m_unshared;
  std::map<const any*, int> m_writerCount;
  std::map<std::string, const parameter*> m_paramByName;
  // The parameters of a bit or vector type: VHDL generics (constants) of
  // std_logic or std_logic_vector, read as the objects of that type.
  std::set<const parameter*> m_vecParams;
  std::set<const parameter*> m_unitInts;  // `$unit` integers, by value
  std::map<std::string, Obj> m_objByName;
  std::map<std::string, const any*> m_keyByName;
  std::set<std::string> m_procVars;
  // In a combinational process: its immediate assertions go to a postponed
  // process (see immediateAssert), under the conditions around them.
  bool m_combAssert = false;
  // The variables of the blocks of the process translated: process
  // variables; of an automatic one, the assignments that set it at each
  // entry of its block.
  std::set<const any*> m_locals;
  // The declarations' initializers (`logic t = e;`), which the model
  // gives as the first assignments of their block, to the variable
  // itself.
  std::map<const any*, const any*> m_localInit;
  // The names the architecture declares (lower case).
  const std::set<std::string>* m_archNames = nullptr;
  std::map<const any*, std::string> m_localEntry;
  bool m_needT0 = false;  // the architecture declares sv_t0
  std::vector<Guard> m_guards;
  std::string m_postponed;
  std::map<const any*, Fn> m_fns;
  // The packages and the `$unit` functions of each file: their texts or
  // refusals, by unit (a package, the first function of a file).
  std::map<const any*, PkgOut> m_pkgOut;
  // The variables of packages: signals of their VHDL packages (by their
  // selected names), or the reason they are not.
  struct PkgVar {
    Obj obj;
    std::string type;
    std::string init;  // a value at time 0 an initial process gives
  };
  std::map<const any*, PkgVar> m_pkgVars;
  std::map<const any*, std::string> m_pkgVarRefused;
  std::map<const any*, std::string> m_pkgInitText;  // integer values
  // Of each package variable (of the elaborated packages' too), the one
  // of its package.
  std::map<const any*, const any*> m_pkgVarCanon;
  std::map<std::string, const any*> m_pkgVarByFull;  // `<pkg>::<name>`

  // The package variable an object is (of a copy of its package, too);
  // null if it is none.
  const any* pkgVarOf(const any* o) const {
    if (o == nullptr) return nullptr;
    if (const auto it = m_pkgVarCanon.find(o); it != m_pkgVarCanon.end())
      return it->second;
    if (const package* p = any_cast<const package*>(o->VpiParent()))
      if (const auto it = m_pkgVarByFull.find(std::string(p->VpiName()) +
                                              "::" + std::string(o->VpiName()));
          it != m_pkgVarByFull.end())
        return it->second;
    return nullptr;
  }
  bool m_pkgsDone = false;
  bool m_xmrsDone = false;
  bool m_pathTailsDone = false;
  std::set<std::string> m_pathTails;  // the last names of the paths
  // The objects of a module that a module reads by a path through an
  // instance of it (`u.n`), by its definition's name: an output port of
  // the entity, `sv_xmr_<n>`, of the object's value (their types).
  std::map<std::string, std::map<std::string, const typespec*>> m_xmrs;
  // Of the module translated: the instances' objects read by a path, an
  // association of each (instance -> object -> signal).
  std::map<std::string, std::map<std::string, std::string>> m_xmrUsed;
  // Of the package translated: its constants of bits, which its functions
  // read.
  std::set<std::string> m_pkgConsts;
  // The overrides of an instance of the generics of its module, by the
  // child's parameter name (instance).
  std::map<std::string, const any*> m_genExprs;
  // A net of a generate block that the module names by its path: an
  // array signal of the architecture (of a dimension per loop of its
  // path), of the block's alias of its element.
  std::map<std::string, Hoist> m_genHoist;  // by "b1.b2.net"
  std::string m_hoistDecls;
  std::vector<std::string> m_genRanges;  // of the loops of m_genPath
  std::vector<std::string> m_genLoopVars;
  bool m_atParents = false;
  // The constants of the package vector parameters a module selects of.
  std::string m_pkgParamDecls;
  // Their functions, by extKey(): translated, or the refusal.
  std::map<std::string, Fn> m_extFns;
  std::map<std::string, std::string> m_extRefused;
  // Of a `$unit` function its file; of a file, the files of the `$unit`
  // functions it calls.
  std::map<std::string, std::filesystem::path> m_unitFileOf;
  std::map<std::filesystem::path, std::set<std::filesystem::path>> m_unitUses;
  // The VHDL names of the objects of the function translated: its body
  // reads and writes only them.
  std::set<std::string> m_fnNames;
  const Fn* m_fnCur = nullptr;
  // The loop variables of the loops translated, by object and by name:
  // their VHDL loop parameters.
  std::map<const any*, std::string> m_loopVars;
  std::map<std::string, std::string> m_loopVarByName;
  int m_loopCount = 0;
  // Of each loop parameter, its first and last values when the bounds are
  // constants that no parameter of the module sets.
  std::map<std::string, std::pair<int64_t, int64_t>> m_loopRange;
  // The values the loop parameters take while an index is checked.
  mutable std::map<std::string, int64_t> m_loopBind;
  // The conditions of the generate branches around, and whether each
  // holds in the branch.
  std::vector<std::pair<const any*, bool>> m_genConds;
  std::set<std::string> m_loopUnsigned;  // of an `int unsigned` variable
  // The variables declared out of their loops that only loops over them
  // read or write: each loop's parameter stands for them.
  std::set<const any*> m_loopOnly;
  const module_inst* m_module = nullptr;  // the module translated
  // The generate blocks translated, from the module's: their names (raw)
  // and whether of a for generate.
  std::vector<std::pair<std::string, bool>> m_genPath;
  // The last `default_nettype of each source of the design ("" if none),
  // once read.
  std::map<std::string, std::string> m_fileNettype;
  // The nets of the generate blocks around that are not translated, why.
  std::map<std::string, std::string> m_genNetWhy;
  // The functions of the generate blocks translated, innermost last, by
  // name: null of one that is not translated.
  std::vector<std::map<std::string, const Fn*>> m_genFnScopes;
  // The names of the functions of the module's generate blocks, of its
  // elaborated instances.
  std::set<std::string> m_genFnNames;
  int m_genCount = 0;
  // The generate blocks translated: their names, and the unnamed ones.
  // By depth (1 for the module's own).
  std::map<int, std::set<std::string>> m_genNamed;
  std::map<int, int> m_genUnnamed;
  // The loop parameters that are generate parameters: constants whose
  // range is known at the parameters' values here.
  std::set<std::string> m_genParams;
};

SvToVhdl::SvToVhdl(const design* d) : m_impl(std::make_unique<Impl>(d)) {}
SvToVhdl::~SvToVhdl() = default;

std::vector<const BaseClass*> SvToVhdl::unitsOf(
    const std::filesystem::path& file) const {
  return m_impl->unitsOf(file);
}

std::string SvToVhdl::translate(const BaseClass* unit) {
  return m_impl->translate(unit);
}

const std::map<std::filesystem::path, std::set<std::filesystem::path>>&
SvToVhdl::unitUses() const {
  return m_impl->unitUses();
}

const std::vector<SvToVhdl::Note>& SvToVhdl::notes() const {
  return m_impl->notes();
}

std::string SvToVhdl::supportPackage() {
  // In pieces: MSVC caps one string literal at 16380 characters.
  return R"(-- Written by Surelog -sv2vhd: the functions its translations call.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package sv2vhd_pkg is
  function sv_u(x : std_logic_vector) return unsigned;
  function sv_u(x : std_logic) return unsigned;
  function sv_u(x : boolean) return unsigned;
  function sv_int(v : integer; n : natural) return unsigned;
  function sv_intu(v : integer; n : natural) return unsigned;
  function sv_true(x : unsigned) return boolean;
  function sv_bit(x : unsigned) return std_logic;
  function sv_sel(c, a, b : unsigned) return unsigned;
  function sv_truth(x : unsigned) return unsigned;
  function sv_is1(x : unsigned) return boolean;
  function sv_lnot(a : unsigned) return unsigned;
  function sv_land(a, b : unsigned) return unsigned;
  function sv_lor(a, b : unsigned) return unsigned;
  function sv_eq(a, b : unsigned) return unsigned;
  function sv_ne(a, b : unsigned) return unsigned;
  function sv_ceq(a, b : unsigned) return unsigned;
  function sv_cne(a, b : unsigned) return unsigned;
  function sv_lt(a, b : unsigned) return unsigned;
  function sv_lts(a, b : unsigned) return unsigned;
  function sv_les(a, b : unsigned) return unsigned;
  function sv_gts(a, b : unsigned) return unsigned;
  function sv_ges(a, b : unsigned) return unsigned;
  function sv_le(a, b : unsigned) return unsigned;
  function sv_gt(a, b : unsigned) return unsigned;
  function sv_ge(a, b : unsigned) return unsigned;
  function sv_eq(a, b : integer) return boolean;
  function sv_ne(a, b : integer) return boolean;
  function sv_ceq(a, b : integer) return boolean;
  function sv_cne(a, b : integer) return boolean;
  function sv_lt(a, b : integer) return boolean;
  function sv_le(a, b : integer) return boolean;
  function sv_gt(a, b : integer) return boolean;
  function sv_ge(a, b : integer) return boolean;
  function sv_and(x : unsigned) return unsigned;
  function sv_or(x : unsigned) return unsigned;
  function sv_xor(x : unsigned) return unsigned;
  function sv_neg(x : unsigned) return unsigned;
  function sv_div(a, b : unsigned) return unsigned;
  function sv_divs(a, b : unsigned) return unsigned;
  function sv_mods(a, b : unsigned) return unsigned;
  function sv_mod(a, b : unsigned) return unsigned;
  function sv_shl(x, n : unsigned) return unsigned;
  function sv_shr(x, n : unsigned) return unsigned;
  function sv_sra(x, n : unsigned) return unsigned;
  function sv_rep(x : unsigned; n : natural) return unsigned;
  function sv_bitsel(x : std_logic_vector; i : unsigned) return std_logic;
  function sv_in(x : std_logic_vector; i : unsigned) return boolean;
  function sv_known(a : unsigned) return boolean;
  function sv_clog2(v : integer) return integer;
  function sv_2s(x : unsigned) return unsigned;
  function sv_fmt_d(x : unsigned; s : boolean; w : integer) return string;
  function sv_fmt_r(x : unsigned; b : positive; w : integer) return string;
  function sv_fmt_c(x : unsigned) return string;
end package sv2vhd_pkg;

package body sv2vhd_pkg is
  -- Whether every bit is 0 or 1.
  function sv_known(a : unsigned) return boolean is
  begin
    for i in a'range loop
      if not (a(i) = '0' or a(i) = '1') then
        return false;
      end if;
    end loop;
    return true;
  end function;

  function sv_known(a, b : unsigned) return boolean is
  begin
    return sv_known(a) and sv_known(b);
  end function;

  function sv_u(x : std_logic_vector) return unsigned is
    variable r : unsigned(x'length - 1 downto 0);
  begin
    r := unsigned(x);
    return r;
  end function;

  function sv_u(x : std_logic) return unsigned is
    variable r : unsigned(0 downto 0);
  begin
    r(0) := x;
    return r;
  end function;

  function sv_u(x : boolean) return unsigned is
  begin
    if x then
      return "1";
    end if;
    return "0";
  end function;

  -- The low n bits of v, two's complement.
  function sv_int(v : integer; n : natural) return unsigned is
    variable r : unsigned(n - 1 downto 0);
    variable s : unsigned(31 downto 0);
  begin
    s := unsigned(to_signed(v, 32));
    for i in r'range loop
      if i < 32 then
        r(i) := s(i);
      else
        r(i) := s(31);
      end if;
    end loop;
    return r;
  end function;

  -- An integer as n bits in an unsigned context: its 32 bits,
  -- zero-extended (IEEE 1800-2017 11.8.2).
  function sv_intu(v : integer; n : natural) return unsigned is
  begin
    return resize(unsigned(to_signed(v, 32)), n);
  end function;

  function sv_true(x : unsigned) return boolean is
  begin
    for i in x'range loop
      if x(i) = '1' then
        return true;
      end if;
    end loop;
    return false;
  end function;

  function sv_bit(x : unsigned) return std_logic is
  begin
    return x(x'right);
  end function;

  -- The value of a 2-state type: an X or Z bit is 0 (6.24.1).
  function sv_2s(x : unsigned) return unsigned is
    variable r : unsigned(x'length - 1 downto 0);
    alias v : unsigned(x'length - 1 downto 0) is x;
  begin
    for i in r'range loop
      if v(i) = '1' then
        r(i) := '1';
      else
        r(i) := '0';
      end if;
    end loop;
    return r;
  end function;

  -- c ? a : b; an X condition merges a and b, bit by bit.
  function sv_sel(c, a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
    variable x : unsigned(a'length - 1 downto 0) := a;
    variable y : unsigned(b'length - 1 downto 0) := b;
  begin
    if c(c'right) = '1' then
      return a;
    elsif c(c'right) = '0' then
      return b;
    end if;
    for i in r'range loop
      if x(i) = y(i) and (x(i) = '0' or x(i) = '1') then
        r(i) := x(i);
      else
        r(i) := 'X';
      end if;
    end loop;
    return r;
  end function;

  -- '1' when a bit is 1, '0' when all are 0, 'X' otherwise.
  function sv_truth(x : unsigned) return unsigned is
    variable unknown : boolean := false;
  begin
    for i in x'range loop
      if x(i) = '1' then
        return "1";
      elsif not (x(i) = '0') then
        unknown := true;
      end if;
    end loop;
    if unknown then
      return "X";
    end if;
    return "0";
  end function;

  function sv_is1(x : unsigned) return boolean is
  begin
    return x(x'right) = '1';
  end function;

  function sv_lnot(a : unsigned) return unsigned is
  begin
    if a(a'right) = '1' then
      return "0";
    elsif a(a'right) = '0' then
      return "1";
    end if;
    return "X";
  end function;

  function sv_land(a, b : unsigned) return unsigned is
  begin
    if a(a'right) = '0' or b(b'right) = '0' then
      return "0";
    elsif a(a'right) = '1' and b(b'right) = '1' then
      return "1";
    end if;
    return "X";
  end function;

  function sv_lor(a, b : unsigned) return unsigned is
  begin
    if a(a'right) = '1' or b(b'right) = '1' then
      return "1";
    elsif a(a'right) = '0' and b(b'right) = '0' then
      return "0";
    end if;
    return "X";
  end function;

  -- A relation of an X or Z bit is X.
  function sv_eq(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a = b);
  end function;

  function sv_ne(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a /= b);
  end function;

  function sv_ceq(a, b : unsigned) return unsigned is
  begin
    return sv_u(std_logic_vector(a) = std_logic_vector(b));
  end function;

  function sv_cne(a, b : unsigned) return unsigned is
  begin
    return sv_u(std_logic_vector(a) /= std_logic_vector(b));
  end function;

  function sv_lt(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a < b);
  end function;

  function sv_lts(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(signed(a) < signed(b));
  end function;

  function sv_les(a, b : unsigned) return unsigned is
  begin
)"
         R"(    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(signed(a) <= signed(b));
  end function;

  function sv_gts(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(signed(a) > signed(b));
  end function;

  function sv_ges(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(signed(a) >= signed(b));
  end function;

  function sv_le(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a <= b);
  end function;

  function sv_gt(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a > b);
  end function;

  function sv_ge(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a >= b);
  end function;

  function sv_eq(a, b : integer) return boolean is
  begin
    return a = b;
  end function;

  function sv_ne(a, b : integer) return boolean is
  begin
    return a /= b;
  end function;

  function sv_ceq(a, b : integer) return boolean is
  begin
    return a = b;
  end function;

  function sv_cne(a, b : integer) return boolean is
  begin
    return a /= b;
  end function;

  function sv_lt(a, b : integer) return boolean is
  begin
    return a < b;
  end function;

  function sv_le(a, b : integer) return boolean is
  begin
    return a <= b;
  end function;

  function sv_gt(a, b : integer) return boolean is
  begin
    return a > b;
  end function;

  function sv_ge(a, b : integer) return boolean is
  begin
    return a >= b;
  end function;

  function sv_and(x : unsigned) return unsigned is
    variable r : std_logic := '1';
  begin
    for i in x'range loop
      r := r and x(i);
    end loop;
    return sv_u(r);
  end function;

  function sv_or(x : unsigned) return unsigned is
    variable r : std_logic := '0';
  begin
    for i in x'range loop
      r := r or x(i);
    end loop;
    return sv_u(r);
  end function;

  function sv_xor(x : unsigned) return unsigned is
    variable r : std_logic := '0';
  begin
    for i in x'range loop
      r := r xor x(i);
    end loop;
    return sv_u(r);
  end function;

  function sv_neg(x : unsigned) return unsigned is
  begin
    return (not x) + 1;
  end function;

  -- A division by zero is X.
  function sv_div(a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
  begin
    if b = 0 then
      r := (others => 'X');
      return r;
    end if;
    r := resize(a / b, a'length);
    return r;
  end function;

  -- Signed division truncates toward zero; the remainder has the sign of
  -- the dividend (VHDL's rem), as in SystemVerilog.
  function sv_divs(a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
  begin
    if not sv_known(a, b) or b = 0 then
      r := (others => 'X');
      return r;
    end if;
    r := unsigned(resize(signed(a) / signed(b), a'length));
    return r;
  end function;

  function sv_mods(a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
  begin
    if not sv_known(a, b) or b = 0 then
      r := (others => 'X');
      return r;
    end if;
    r := unsigned(resize(signed(a) rem signed(b), a'length));
    return r;
  end function;

  function sv_mod(a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
  begin
    if b = 0 then
      r := (others => 'X');
      return r;
    end if;
    r := resize(a rem b, a'length);
    return r;
  end function;

  -- A shift by n >= the width gives zeros.
  function sv_shl(x, n : unsigned) return unsigned is
    variable r : unsigned(x'length - 1 downto 0) := (others => '0');
  begin
    if n < x'length then
      r := shift_left(x, to_integer(n));
    end if;
    return r;
  end function;

  function sv_shr(x, n : unsigned) return unsigned is
    variable r : unsigned(x'length - 1 downto 0) := (others => '0');
  begin
    if n < x'length then
      r := shift_right(x, to_integer(n));
    end if;
    return r;
  end function;

  -- Arithmetic shift right: the sign bit fills (all of it from a shift
  -- of the width or more).
  function sv_sra(x, n : unsigned) return unsigned is
    variable r : unsigned(x'length - 1 downto 0);
  begin
    r := unsigned(shift_right(signed(x), x'length - 1));
    if n < x'length then
      r := unsigned(shift_right(signed(x), to_integer(n)));
    end if;
    return r;
  end function;

  function sv_rep(x : unsigned; n : natural) return unsigned is
    variable r : unsigned(n * x'length - 1 downto 0);
  begin
    for i in 0 to n - 1 loop
      r((i + 1) * x'length - 1 downto i * x'length) := x;
    end loop;
    return r;
  end function;

  -- A bit beyond the vector is X.
  function sv_bitsel(x : std_logic_vector; i : unsigned) return std_logic is
  begin
    if sv_in(x, i) then
      return x(to_integer(i));
    end if;
    return 'X';
  end function;

  function sv_in(x : std_logic_vector; i : unsigned) return boolean is
  begin
    if not sv_known(i) then
      return false;
    end if;
    return i <= x'high and i >= x'low;
  end function;

  function sv_clog2(v : integer) return integer is
    variable r : integer := 0;
  begin
    while 2 ** r < v loop
      r := r + 1;
    end loop;
    return r;
  end function;

  -- The decimal digits of a known value.
  function sv_dec(x : unsigned) return string is
    variable v : unsigned(x'length - 1 downto 0) := x;
    variable r : string(1 to x'length / 3 + 2);
    variable k : natural := r'high;
  begin
    loop
      r(k) := character'val(character'pos('0') + to_integer(v mod 10));
      k := k - 1;
      v := v / 10;
      exit when v = 0;
    end loop;
    return r(k + 1 to r'high);
  end function;

  -- The number of decimal digits of a known value.
  function sv_ndig(x : unsigned) return natural is
    variable v : unsigned(x'length - 1 downto 0) := x;
    variable k : natural := 0;
  begin
    loop
      k := k + 1;
      v := v / 10;
      exit when v = 0;
    end loop;
    return k;
  end function;

  function sv_pad(t : string; w : natural; c : character) return string is
  begin
    if t'length >= w then
      return t;
    end if;
    return (1 to w - t'length => c) & t;
  end function;

  -- $display's %d of x (IEEE 1800-2023 21.2.1.3): right-justified in w
  -- characters, of w < 0 the width of the largest value of its bits (and
  -- a sign if signed); x if all its bits are X, X if some, z and Z of Z.
  function sv_fmt_d(x : unsigned; s : boolean; w : integer) return string is
    constant n : natural := x'length;
    variable v : unsigned(n - 1 downto 0);
    variable nx, nz : natural := 0;
    variable width : natural;
  begin
    if n = 0 then
      return "0";
    end if;
    for i in x'range loop
      case x(i) is
        when '0' | '1' | 'L' | 'H' => null;
        when 'Z' => nz := nz + 1;
        when others => nx := nx + 1;
      end case;
    end loop;
    if w >= 0 then
      width := w;
    elsif s then
      width := sv_ndig(shift_left(to_unsigned(1, n), n - 1)) + 1;
    else
      width := sv_ndig((n - 1 downto 0 => '1'));
    end if;
    if nx = n then
      return sv_pad("x", width, ' ');
    elsif nx > 0 then
      return sv_pad("X", width, ' ');
    elsif nz = n then
      return sv_pad("z", width, ' ');
    elsif nz > 0 then
      return sv_pad("Z", width, ' ');
    end if;
    v := unsigned(to_x01(std_logic_vector(x)));
    if s and v(n - 1) = '1' then
      return sv_pad("-" & sv_dec((not v) + 1), width, ' ');
    end if;
    return sv_pad(sv_dec(v), width, ' ');
  end function;

  -- %b, %o, %h of x, b bits a digit: all its digits, or of w = 0 without
  -- the leading zeros; a digit x if all its bits are X, X if some, z and Z
  -- of Z (IEEE 1800-2023 21.2.1.3).
  function sv_fmt_r(x : unsigned; b : positive; w : integer) return string is
)"
         R"(    constant n : natural := x'length;
    constant nd : natural := (n + b - 1) / b;
    constant hex : string(1 to 16) := "0123456789abcdef";
    variable v : std_logic_vector(nd * b - 1 downto 0) := (others => '0');
    variable r : string(1 to nd);
    variable nx, nz, m, d : natural;
  begin
    if n = 0 then
      return "0";
    end if;
    v(n - 1 downto 0) := std_logic_vector(x);
    for i in 0 to nd - 1 loop
      nx := 0;
      nz := 0;
      d := 0;
      m := b;
      if i = 0 and n mod b /= 0 then
        m := n mod b;
      end if;
      for j in 0 to m - 1 loop
        case v((nd - 1 - i) * b + j) is
          when '0' | 'L' => null;
          when '1' | 'H' => d := d + 2 ** j;
          when 'Z' => nz := nz + 1;
          when others => nx := nx + 1;
        end case;
      end loop;
      if nx = m then
        r(i + 1) := 'x';
      elsif nx > 0 then
        r(i + 1) := 'X';
      elsif nz = m then
        r(i + 1) := 'z';
      elsif nz > 0 then
        r(i + 1) := 'Z';
      else
        r(i + 1) := hex(d + 1);
      end if;
    end loop;
    if w = 0 then
      for i in 1 to nd - 1 loop
        if r(i) /= '0' then
          return r(i to nd);
        end if;
      end loop;
      return r(nd to nd);
    end if;
    return r;
  end function;

  -- %c of x: the character of its low 8 bits.
  function sv_fmt_c(x : unsigned) return string is
    variable v : unsigned(7 downto 0) := (others => '0');
  begin
    if not sv_known(x) then
      return "x";
    end if;
    v := resize(unsigned(to_x01(std_logic_vector(x))), 8);
    return (1 => character'val(to_integer(v)));
  end function;
end package body sv2vhd_pkg;
)";
}

}  // namespace SURELOG
