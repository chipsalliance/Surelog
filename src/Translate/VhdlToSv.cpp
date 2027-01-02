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
 * File:   VhdlToSv.cpp
 *
 * VHDL -> SystemVerilog, from the UHDM definitions of the VHDL units.
 *
 * The VHDL meaning is kept, where SystemVerilog differs:
 * - an expression of VHDL is self-sized, one of SystemVerilog is sized by
 *   its context: each vector arithmetic, shift and complement is written
 *   inside a size cast of its VHDL width (`(W)'(a + b)`), so that no
 *   context widens it;
 * - std_logic "=" compares the enumeration values ('X' = 'X'): `===`;
 *   numeric_std "=" on unsigned / signed is numeric: `==` (a metavalue
 *   gives X where VHDL gives FALSE, see docs/translate.md);
 * - a VHDL integer is a 32-bit int, the integer of VHDL-2008 and the type
 *   SystemVerilog code connects to a VHDL integer port (VHDL-2019 widened
 *   it to 64 bits: a value beyond 32 bits is refused); a range-constrained
 *   one, which a signal or port holds as the vector of its range, is read
 *   as int'(v);
 * - a process is always_ff when it is the clocked template (an if on
 *   rising_edge / falling_edge, with an asynchronous reset before it),
 *   always_comb when its sensitivity list holds every signal it reads;
 *   otherwise it is refused.
 * Everything else that has no exact SystemVerilog form is refused.
 */

#include "Surelog/Translate/VhdlToSv.h"

#include <uhdm/uhdm.h>
#include <uhdm/uhdm_vpi_user.h>

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <exception>
#include <fstream>
#include <functional>
#include <iterator>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "Surelog/Translate/SvToVhdl.h"

namespace SURELOG {

using namespace UHDM;  // NOLINT

namespace {

std::string lower(std::string_view s) {
  std::string r(s);
  for (char& c : r) c = static_cast<char>(std::tolower((unsigned char)c));
  return r;
}

// "work@x" -> "x", "lib@x" -> "x".
std::string_view unitName(std::string_view n) {
  if (size_t at = n.find('@'); at != std::string_view::npos)
    return n.substr(at + 1);
  return n;
}

const std::unordered_set<std::string_view>& svKeywords() {
  static const std::unordered_set<std::string_view> k = {"accept_on",
                                                         "alias",
                                                         "always",
                                                         "always_comb",
                                                         "always_ff",
                                                         "always_latch",
                                                         "and",
                                                         "assert",
                                                         "assign",
                                                         "assume",
                                                         "automatic",
                                                         "before",
                                                         "begin",
                                                         "bind",
                                                         "bins",
                                                         "binsof",
                                                         "bit",
                                                         "break",
                                                         "buf",
                                                         "bufif0",
                                                         "bufif1",
                                                         "byte",
                                                         "case",
                                                         "casex",
                                                         "casez",
                                                         "cell",
                                                         "chandle",
                                                         "checker",
                                                         "class",
                                                         "clocking",
                                                         "cmos",
                                                         "config",
                                                         "const",
                                                         "constraint",
                                                         "context",
                                                         "continue",
                                                         "cover",
                                                         "covergroup",
                                                         "coverpoint",
                                                         "cross",
                                                         "deassign",
                                                         "default",
                                                         "defparam",
                                                         "design",
                                                         "disable",
                                                         "dist",
                                                         "do",
                                                         "edge",
                                                         "else",
                                                         "end",
                                                         "endcase",
                                                         "endchecker",
                                                         "endclass",
                                                         "endclocking",
                                                         "endconfig",
                                                         "endfunction",
                                                         "endgenerate",
                                                         "endgroup",
                                                         "endinterface",
                                                         "endmodule",
                                                         "endpackage",
                                                         "endprimitive",
                                                         "endprogram",
                                                         "endproperty",
                                                         "endspecify",
                                                         "endsequence",
                                                         "endtable",
                                                         "endtask",
                                                         "enum",
                                                         "event",
                                                         "eventually",
                                                         "expect",
                                                         "export",
                                                         "extends",
                                                         "extern",
                                                         "final",
                                                         "first_match",
                                                         "for",
                                                         "force",
                                                         "foreach",
                                                         "forever",
                                                         "fork",
                                                         "forkjoin",
                                                         "function",
                                                         "generate",
                                                         "genvar",
                                                         "global",
                                                         "highz0",
                                                         "highz1",
                                                         "if",
                                                         "iff",
                                                         "ifnone",
                                                         "ignore_bins",
                                                         "illegal_bins",
                                                         "implements",
                                                         "implies",
                                                         "import",
                                                         "incdir",
                                                         "include",
                                                         "initial",
                                                         "inout",
                                                         "input",
                                                         "inside",
                                                         "instance",
                                                         "int",
                                                         "integer",
                                                         "interconnect",
                                                         "interface",
                                                         "intersect",
                                                         "join",
                                                         "join_any",
                                                         "join_none",
                                                         "large",
                                                         "let",
                                                         "liblist",
                                                         "library",
                                                         "local",
                                                         "localparam",
                                                         "logic",
                                                         "int",
                                                         "macromodule",
                                                         "matches",
                                                         "medium",
                                                         "modport",
                                                         "module",
                                                         "nand",
                                                         "negedge",
                                                         "nettype",
                                                         "new",
                                                         "nexttime",
                                                         "nmos",
                                                         "nor",
                                                         "noshowcancelled",
                                                         "not",
                                                         "notif0",
                                                         "notif1",
                                                         "null",
                                                         "or",
                                                         "output",
                                                         "package",
                                                         "packed",
                                                         "parameter",
                                                         "pmos",
                                                         "posedge",
                                                         "primitive",
                                                         "priority",
                                                         "program",
                                                         "property",
                                                         "protected",
                                                         "pull0",
                                                         "pull1",
                                                         "pulldown",
                                                         "pullup",
                                                         "pulsestyle_ondetect",
                                                         "pulsestyle_onevent",
                                                         "pure",
                                                         "rand",
                                                         "randc",
                                                         "randcase",
                                                         "randsequence",
                                                         "rcmos",
                                                         "real",
                                                         "realtime",
                                                         "ref",
                                                         "reg",
                                                         "reject_on",
                                                         "release",
                                                         "repeat",
                                                         "restrict",
                                                         "return",
                                                         "rnmos",
                                                         "rpmos",
                                                         "rtran",
                                                         "rtranif0",
                                                         "rtranif1",
                                                         "s_always",
                                                         "s_eventually",
                                                         "s_nexttime",
                                                         "s_until",
                                                         "s_until_with",
                                                         "scalared",
                                                         "sequence",
                                                         "shortint",
                                                         "shortreal",
                                                         "showcancelled",
                                                         "signed",
                                                         "small",
                                                         "soft",
                                                         "solve",
                                                         "specify",
                                                         "specparam",
                                                         "static",
                                                         "string",
                                                         "strong",
                                                         "strong0",
                                                         "strong1",
                                                         "struct",
                                                         "super",
                                                         "supply0",
                                                         "supply1",
                                                         "sync_accept_on",
                                                         "sync_reject_on",
                                                         "table",
                                                         "tagged",
                                                         "task",
                                                         "this",
                                                         "throughout",
                                                         "time",
                                                         "timeprecision",
                                                         "timeunit",
                                                         "tran",
                                                         "tranif0",
                                                         "tranif1",
                                                         "tri",
                                                         "tri0",
                                                         "tri1",
                                                         "triand",
                                                         "trior",
                                                         "trireg",
                                                         "type",
                                                         "typedef",
                                                         "union",
                                                         "unique",
                                                         "unique0",
                                                         "unsigned",
                                                         "until",
                                                         "until_with",
                                                         "untyped",
                                                         "use",
                                                         "uwire",
                                                         "var",
                                                         "vectored",
                                                         "virtual",
                                                         "void",
                                                         "wait",
                                                         "wait_order",
                                                         "wand",
                                                         "weak",
                                                         "weak0",
                                                         "weak1",
                                                         "while",
                                                         "wildcard",
                                                         "wire",
                                                         "with",
                                                         "within",
                                                         "wor",
                                                         "xnor",
                                                         "xor"};
  return k;
}

// A width or a bound, as a linear form over atoms (generic names or
// parenthesized SystemVerilog expressions) so that two can be compared.
struct Lin {
  std::map<std::string, int64_t> t;
  int64_t c = 0;
  bool isConst() const { return t.empty(); }
  Lin operator+(const Lin& o) const {
    Lin r = *this;
    for (const auto& [a, k] : o.t)
      if ((r.t[a] += k) == 0) r.t.erase(a);
    r.c += o.c;
    return r;
  }
  Lin scaled(int64_t k) const {
    Lin r;
    if (k == 0) return r;
    for (const auto& [a, v] : t) r.t[a] = v * k;
    r.c = c * k;
    return r;
  }
  Lin operator-(const Lin& o) const { return *this + o.scaled(-1); }
  bool operator==(const Lin& o) const { return t == o.t && c == o.c; }
  static Lin of(int64_t v) {
    Lin r;
    r.c = v;
    return r;
  }
  static Lin atom(const std::string& a) {
    Lin r;
    r.t[a] = 1;
    return r;
  }
  std::string str() const {
    std::string s;
    for (const auto& [a, k] : t) {
      if (k == 1) {
        s += s.empty() ? a : "+" + a;
      } else if (k == -1) {
        s += "-" + a;
      } else {
        if (!s.empty() && k > 0) s += "+";
        s += std::to_string(k) + "*" + a;
      }
    }
    if (c != 0 || s.empty()) {
      if (!s.empty() && c > 0) s += "+";
      s += std::to_string(c);
    }
    return s;
  }
};

// The VHDL type of an expression, as far as its SystemVerilog form needs.
struct Ty {
  enum K {
    Unknown,
    Bit,
    Bool,
    Int,
    Vec,
    Enum,
    Rec,
    Arr,
    Str,
    Time,
    Real,
    File,
    Ptr,  // an access value: a handle of a class
    Char  // a CHARACTER: its position, a byte
  };
  K k = Unknown;
  bool numeric = false;  // numeric_std unsigned / signed
  bool sign = false;
  bool hasWidth = false;
  Lin w;
  bool rangedInt = false;  // an integer held as the vector of its range
  const typespec* ts = nullptr;
};

}  // namespace

class VhdlToSv::Impl {
 public:
  explicit Impl(const design* d) : m_design(d) {}

  [[noreturn]] void refuse(const any* at, const std::string& what) {
    throw Refusal{at, what};
  }

  // ------------------------------------------------------------ source text
  const std::vector<std::string>& lines(std::string_view file) {
    auto it = m_lines.find(std::string(file));
    if (it != m_lines.end()) return it->second;
    std::vector<std::string>& v = m_lines[std::string(file)];
    std::ifstream in{std::string(file)};
    std::string l;
    while (std::getline(in, l)) v.push_back(l);
    return v;
  }

  static bool idChar(char c) {
    return std::isalnum((unsigned char)c) || c == '_';
  }

  // The name of `decl` as its declaration spells it (VHDL is not case
  // sensitive; UHDM holds names in lower case): the word at its location,
  // or the first one after it on that line, equal but for case to `name`.
  std::string spelled(const any* decl, std::string_view name) {
    std::string lname = lower(name);
    if (decl == nullptr || decl->VpiLineNo() == 0) return lname;
    const std::vector<std::string>& ls = lines(decl->VpiFile());
    if (decl->VpiLineNo() > ls.size()) return lname;
    const std::string& l = ls[decl->VpiLineNo() - 1];
    size_t from = decl->VpiColumnNo() ? decl->VpiColumnNo() - 1 : 0;
    for (size_t i = from; i + lname.size() <= l.size(); i++) {
      if (i > 0 && idChar(l[i - 1])) continue;
      if (i + lname.size() < l.size() && idChar(l[i + lname.size()])) continue;
      if (lower(std::string_view(l).substr(i, lname.size())) == lname)
        return l.substr(i, lname.size());
    }
    return lname;
  }

  // The type mark of the declaration of `o` (`: time`), in lower case, its
  // last name (std.standard.time): "" where the text does not show it.
  std::string typeMark(const any* o) {
    if (o == nullptr || o->VpiLineNo() == 0) return "";
    const std::vector<std::string>& ls = lines(o->VpiFile());
    size_t col = o->VpiColumnNo() ? o->VpiColumnNo() - 1 : 0;
    std::string mark;
    bool colon = false;
    for (size_t l = o->VpiLineNo() - 1; l < ls.size(); l++, col = 0) {
      const std::string& t = ls[l];
      for (size_t i = col; i < t.size(); i++) {
        const char ch = t[i];
        if (ch == '-' && i + 1 < t.size() && t[i + 1] == '-') break;
        if (!colon) {
          if (ch == ';' || ch == ')' || ch == '(') return "";
          if (ch == ':') colon = true;
          continue;
        }
        if (std::isalnum(static_cast<unsigned char>(ch)) || ch == '_') {
          mark +=
              static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
        } else if (ch == '.' && !mark.empty()) {
          mark.clear();
        } else if (!mark.empty() ||
                   !std::isspace(static_cast<unsigned char>(ch))) {
          return mark;
        }
      }
      if (!mark.empty()) return mark;
    }
    return mark;
  }

  // Whether the declaration of `o` writes its initial value (`:= v`), or
  // the object has the implicit one, T'left.
  bool explicitInit(const any* o) {
    if (o == nullptr || o->VpiLineNo() == 0) return true;
    const std::vector<std::string>& ls = lines(o->VpiFile());
    size_t col = o->VpiColumnNo() ? o->VpiColumnNo() - 1 : 0;
    int paren = 0;
    for (size_t l = o->VpiLineNo() - 1; l < ls.size(); l++, col = 0) {
      const std::string& t = ls[l];
      for (size_t i = col; i < t.size(); i++) {
        if (t[i] == '-' && i + 1 < t.size() && t[i + 1] == '-') break;
        if (t[i] == '(') paren++;
        if (t[i] == ')') {
          if (paren == 0) return false;  // the end of an interface element
          paren--;
        }
        if (t[i] == ';' && paren == 0) return false;
        if (t[i] == ':' && i + 1 < t.size() && t[i + 1] == '=') return true;
      }
    }
    return false;
  }

  // A concurrent assignment that drives its signal from the signal itself
  // alone, after a delay (a clock generator: clk <= not clk after 5 ns):
  // the signal, or null.  Its driver has one pending transaction at most
  // (the process runs on an event of the signal, which that transaction
  // alone makes), so no delay mechanism deletes one.
  const any* selfTimed(const cont_assign* ca) {
    if (ca->Delay() == nullptr) return nullptr;
    const ref_obj* l = any_cast<const ref_obj*>(ca->Lhs());
    const any* sig = l ? l->Actual_group() : nullptr;
    if (sig == nullptr || isVariable(sig)) return nullptr;
    std::set<const any*> rd;
    reads(ca->Rhs(), rd);
    if (rd.size() != 1 || !rd.count(sig)) return nullptr;
    if (const operation* o = any_cast<const operation*>(ca->Rhs()))
      if (o->VpiOpType() == vpiConditionOp) return nullptr;
    return sig;
  }

  // The initial value of an object, as an initializer (" = v"), or "".
  // The initializer giving an integer object its VHDL initial value
  // T'left when SystemVerilog's 0 differs; empty for other types.
  std::string intLeftOf(const typespec* ts, const any* o) {
    Ty t = tyOfTs(ts, o);
    if (t.k != Ty::Int) return "";
    const range* r = nullptr;
    if (const int_typespec* it = any_cast<const int_typespec*>(ts))
      if (it->Ranges() && !it->Ranges()->empty()) r = it->Ranges()->front();
    if (const logic_typespec* lt = any_cast<const logic_typespec*>(ts)) {
      // A ranged integer held as a vector: the range is its alias's.
      if (const int_typespec* it =
              any_cast<const int_typespec*>(actualTs(lt->Typedef_alias())))
        if (it->Ranges() && !it->Ranges()->empty()) r = it->Ranges()->front();
    }
    if (r == nullptr && ts != nullptr) {
      // STD.STANDARD's subtypes are held without their range.
      const std::string n = lower(ts->VpiName());
      if (n == "natural") return "";
      if (n == "positive") return " = 1";
    }
    if (r == nullptr) {
      if (t.rangedInt) refuse(o, "integer object whose range is not known");
      return " = -2147483648";
    }
    int64_t v = 0;
    if (constEval(r->Left_expr(), v) && v == 0) return "";
    return " = " + intOperandOf(r->Left_expr(), t);
  }

  std::string intOperandOf(const expr* x, const Ty& t) {
    Ty want = t;
    return ex(x, &want);
  }

  // Whether a type is VHDL's BIT or BIT_VECTOR (not BOOLEAN), whose 'left
  // is '0'.
  static bool bitType(const typespec* ts) {
    return ts && ts->UhdmType() == uhdmbit_typespec && !named(ts, {"boolean"});
  }

  // The value T'left of a type, which an object declared without an
  // initial value starts at, as a SystemVerilog value; `needed` is set when
  // it is not what the SystemVerilog object starts at anyway (x for
  // std_logic, 0 for an int).  "" when it is not known.
  std::string leftValue(const typespec* ts, const any* at, bool& needed,
                        int depth = 0) {
    if (ts == nullptr || depth > 16) return "";
    Ty t = tyOfTs(ts, at);
    switch (t.k) {
      // TIME'LEFT, TIME'LOW; DELAY_LENGTH's, 0 fs.  The model keeps no
      // range of another subtype of TIME (it is TIME), so the declaration
      // must name TIME.
      case Ty::Time: {
        if (named(ts, {"delay_length"})) return "0";
        if (typeMark(at) != "time")
          refuse(at,
                 "object of a subtype of time, of no initial value (its "
                 "left bound is not known)");
        needed = true;
        return fsLiteral(INT64_MIN);
      }
      // REAL'LEFT, REAL'LOW: the most negative double; of a subtype, the
      // left bound of its range.
      case Ty::Real: {
        const real_typespec* rt = any_cast<const real_typespec*>(ts);
        needed = true;
        if (rt && rt->Ranges() && !rt->Ranges()->empty())
          return ex(rt->Ranges()->front()->Left_expr());
        if (named(ts, {"real"})) return "-1.7976931348623157e+308";
        refuse(at,
               "object of a subtype of real, of no initial value (its "
               "left bound is not known)");
      }
      case Ty::Int: {
        const std::string s = intLeftOf(ts, at);
        if (s.empty()) return "0";
        needed = true;
        return s.substr(3);  // " = v"
      }
      case Ty::Bool:
        needed = true;
        return "1'b0";
      case Ty::Bit:
        if (!bitType(ts)) return "1'bx";
        needed = true;
        return "1'b0";
      case Ty::Vec:
        if (!bitType(ts)) return "'x";
        needed = true;
        return "'0";
      case Ty::Enum: {
        const enum_typespec* e = any_cast<const enum_typespec*>(ts);
        if (e == nullptr || e->Enum_consts() == nullptr ||
            e->Enum_consts()->empty())
          return "";
        needed = true;
        return qualName(e->Enum_consts()->front());
      }
      case Ty::Rec: {
        const struct_typespec* st = any_cast<const struct_typespec*>(ts);
        if (st == nullptr || st->Members() == nullptr) return "";
        std::string r = "'{";
        std::string sep;
        bool any = false;
        for (const typespec_member* m : *st->Members()) {
          const std::string v =
              leftValue(actualTs(m->Typespec()), m, any, depth + 1);
          if (v.empty()) return "";
          r.append(sep).append(declName(m)).append(": ").append(v);
          sep = ", ";
        }
        if (any) needed = true;
        return r + "}";
      }
      case Ty::Arr: {
        const array_typespec* a = any_cast<const array_typespec*>(ts);
        if (a == nullptr) return "";
        bool any = false;
        const std::string v =
            leftValue(actualTs(a->Elem_typespec()), at, any, depth + 1);
        if (v.empty()) return "";
        if (any) needed = true;
        return "'{default: " + v + "}";
      }
      case Ty::Ptr:
        return "null";
      default:
        return "";
    }
  }

  // The initializer of an object declared without an initial value: T'left
  // where SystemVerilog's starting value differs.
  std::string leftInit(const any* o) {
    bool needed = false;
    const std::string v = leftValue(objTs(o), o, needed);
    return needed && !v.empty() ? " = " + v : "";
  }

  std::string initializer(const any* o, const expr* init) {
    // A line starts empty (null), a file closed (0) unless it is opened.
    if (const typespec* ots = objTs(o); lineTs(ots) || textTs(ots)) {
      if (init == nullptr) return "";
      if (textTs(ots)) return " = " + fileOpen(init);
      refuse(o, "line of an initial value (not translated yet)");
    }
    // An access value starts null, the null handle.
    if (ptrTs(objTs(o)) && init == nullptr) return "";
    if (init == nullptr) return leftInit(o);
    Ty t = tyOfTs(objTs(o), o);
    if (!explicitInit(o)) {
      // T'left: X, as 'U', for a value of std_logic; '0' for BIT; the left
      // of the 32-bit range for an integer; else the value.
      if (t.k == Ty::Bit || t.k == Ty::Vec || t.k == Ty::Rec ||
          t.k == Ty::Arr || t.k == Ty::Time || t.k == Ty::Real)
        return leftInit(o);
      if (t.k == Ty::Int && !t.rangedInt)
        if (const constant* c = any_cast<const constant*>(init)) {
          int64_t v;
          if (intValue(c, v) && v < INT32_MIN) return " = -2147483648";
        }
    }
    return " = " + ex(init, &t);
  }

  static std::string escaped(const std::string& n) {
    if (svKeywords().count(n)) return "\\" + n + " ";
    // A VHDL extended identifier, \a b\: an escaped SystemVerilog one
    // whose name keeps the backslashes, so that it differs from the basic
    // identifier a.  An escaped identifier ends at a white space.
    if (!n.empty() && n.front() == '\\') {
      for (char c : n)
        if (std::isspace(static_cast<unsigned char>(c)))
          throw VhdlToSv::Refusal{nullptr,
                                  "extended identifier " + n + " with a space"};
      return "\\" + n + " ";
    }
    // A name with another character (a user attribute, e'attr): escaped.
    bool plain = !n.empty() && !std::isdigit(static_cast<unsigned char>(n[0]));
    for (char c : n)
      if (!std::isalnum(static_cast<unsigned char>(c)) && c != '_' && c != '$')
        plain = false;
    if (!plain && !n.empty()) {
      for (char c : n)
        if (std::isspace(static_cast<unsigned char>(c)))
          throw VhdlToSv::Refusal{nullptr, "name " + n + " with a space"};
      return "\\" + n + " ";
    }
    return n;
  }

  std::string declName(const any* decl) {
    if (decl == nullptr) return "";
    if (auto it = m_subst.find(decl); it != m_subst.end()) return it->second;
    if (decl->UhdmType() == uhdmfunction || decl->UhdmType() == uhdmtask)
      return subName(decl);
    std::string n(unitName(decl->VpiName()));
    if (size_t dot = n.rfind('.'); dot != std::string::npos)
      n = n.substr(dot + 1);
    return escaped(spelled(decl, n));
  }

  // Of a procedure inlined at a call: the name of each of its formals and
  // variables there (a signal formal: its actual), and the actual of each
  // signal formal (its type, of an unconstrained formal).
  std::map<const any*, std::string> m_subst;
  std::map<const any*, const any*> m_substActual;
  std::map<const any*, const any*> m_formalActual;  // of an input formal
  // Of a subprogram specialized for the types of its actuals: the type of
  // each unconstrained formal, and of its value.
  std::map<const any*, const typespec*> m_formalTs;
  // The value type of the specialization being translated ("" but of an
  // unconstrained one), and of the last one a call named.
  struct SpecRet {
    std::string sv;
    Ty ty;
  };
  SpecRet m_specRet, m_lastSpecRet;
  std::map<std::string, std::string> m_specNames;  // of the unit
  std::vector<std::string> m_specs;                // their text

  // An array type of no range: of a formal, or a function's value, that
  // takes that of its actual.
  static bool unconstrainedTs(const typespec* ts) {
    if (const logic_typespec* lt = any_cast<const logic_typespec*>(ts))
      return (lt->Ranges() == nullptr || lt->Ranges()->empty()) &&
             (lt->VpiVector() ||
              named(ts, {"std_logic_vector", "std_ulogic_vector", "signed",
                         "unsigned", "unresolved_signed", "unresolved_unsigned",
                         "u_signed", "u_unsigned"}));
    if (const bit_typespec* bt = any_cast<const bit_typespec*>(ts))
      return (bt->Ranges() == nullptr || bt->Ranges()->empty()) &&
             (bt->VpiVector() || named(ts, {"bit_vector"}));
    if (const array_typespec* at = any_cast<const array_typespec*>(ts))
      return at->Ranges() == nullptr || at->Ranges()->empty();
    return false;
  }

  // Whether a subprogram is translated at each call, for the types of the
  // actuals: of an unconstrained formal or value (SystemVerilog has no
  // unconstrained array: each call is of the types it passes).
  bool specialized(const task_func* tf) {
    if (tf->Io_decls())
      for (const io_decl* io : *tf->Io_decls())
        if (unconstrainedTs(actualTs(io->Typespec()))) return true;
    if (const function* fn = any_cast<const function*>(tf))
      return fn->Return() && unconstrainedTs(objTs(fn->Return()));
    return false;
  }

  // The type of an actual, for an unconstrained formal.
  const typespec* actualTypeOf(const any* a) {
    // (Of a slice or an expression, the model holds no type of its own
    // range.)
    const typespec* ts = nullptr;
    if (a->UhdmType() == uhdmref_obj)
      ts = objTs(any_cast<const ref_obj*>(a)->Actual_group());
    if (ts == nullptr || unconstrainedTs(ts))
      refuse(a,
             "actual of an unconstrained formal that is not the name of "
             "an object of a constrained type (not translated yet)");
    return ts;
  }

  // The formals a call gives types to; `args`: its actuals, defaults for
  // those it omits.
  void bindFormals(const task_func* tf, const tf_call* c,
                   std::map<const any*, const typespec*>& binds) {
    std::vector<const any*> args;
    if (c->Tf_call_args())
      for (const any* a : *c->Tf_call_args()) args.push_back(a);
    size_t k = 0;
    if (tf->Io_decls())
      for (const io_decl* io : *tf->Io_decls()) {
        const any* a = k < args.size() ? args[k] : io->Expr();
        k++;
        if (!unconstrainedTs(actualTs(io->Typespec()))) continue;
        if (a == nullptr)
          refuse(c,
                 "call that omits formal " + declName(io) + ", of no default");
        binds[io] = actualTypeOf(a);
      }
  }

  // The name of the specialization of a subprogram for the types of the
  // actuals of a call: translated the first time.
  std::string specialize(const task_func* tf, const tf_call* c) {
    std::map<const any*, const typespec*> binds;
    bindFormals(tf, c, binds);
    // The key: the subprogram and the types it is translated for.
    std::string key = std::to_string(reinterpret_cast<uintptr_t>(tf));
    std::map<const any*, const typespec*> saved = m_formalTs;
    for (const auto& [io, ts] : binds) m_formalTs[io] = ts;
    struct Restore {
      VhdlToSv::Impl& self;
      std::map<const any*, const typespec*> saved;
      SpecRet ret;
      ~Restore() {
        self.m_formalTs = saved;
        self.m_specRet = ret;
      }
    } restore{*this, saved, m_specRet};
    if (tf->Io_decls())
      for (const io_decl* io : *tf->Io_decls())
        if (binds.count(io)) key += "|" + svType(binds[io], c);
    // A value of no range: of the type of what it returns (a function of
    // several returns: of the first, which the others match or VHDL fails
    // at run time).
    m_specRet = SpecRet();
    if (const function* fn = any_cast<const function*>(tf);
        fn && fn->Return() && unconstrainedTs(objTs(fn->Return()))) {
      const any* rv = nullptr;
      contains(tf->Stmt(), [&](const any* x) {
        const return_stmt* r = any_cast<const return_stmt*>(x);
        if (r && r->VpiCondition()) rv = r->VpiCondition();
        return rv != nullptr;
      });
      // Of an object: its type; else of a vector of known width (an
      // operation of numeric_std: its index is w-1 downto 0).
      const typespec* rts = nullptr;
      if (rv && rv->UhdmType() == uhdmref_obj)
        rts = objTs(any_cast<const ref_obj*>(rv)->Actual_group());
      if (rts && !unconstrainedTs(rts)) {
        m_specRet.sv = svType(rts, tf);
        m_specRet.ty = tyOfTs(rts, tf);
      } else if (Ty t = tyOrUnknown(rv); rv && t.k == Ty::Vec && t.hasWidth &&
                                         t.w.isConst() && t.w.c > 0) {
        m_specRet.sv = std::string(t.sign ? "logic signed" : "logic") + " [" +
                       std::to_string(t.w.c - 1) + ":0]";
        m_specRet.ty = t;
      } else {
        refuse(tf,
               "function of an unconstrained value whose width is not "
               "known");
      }
      m_lastSpecRet = m_specRet;
      key += "->" + m_specRet.sv;
    }
    if (auto it = m_specNames.find(key); it != m_specNames.end())
      return it->second;
    size_t n = 0;
    for (const auto& [k, v] : m_specNames)
      if (k.substr(0, k.find('|')) == key.substr(0, key.find('|'))) n++;
    // (Of a subprogram of another package, translated in this unit: of
    // the package's name too, apart from the unit's own.)
    std::string name = declName(tf) + "__" + std::to_string(n + 1);
    if (const package* p = any_cast<const package*>(tf->VpiParent());
        p && lower(unitName(p->VpiName())) != m_unitPackage)
      name = declName(p) + "__" + name;
    // (Named first, for a recursive call; unnamed again when refused,
    // where a caller only asks its type.)
    m_specNames[key] = name;
    try {
      m_specs.push_back(subprogram(tf, name));
    } catch (const VhdlToSv::Refusal&) {
      m_specNames.erase(key);
      throw;
    }
    return name;
  }
  std::vector<std::string> m_returnLabel;  // of the procedure inlined
  int m_inlines = 0;

  // A procedure of a signal formal that is the actual itself (out, inout,
  // or in and the procedure waits): a task takes no signal (a ref argument
  // takes no nonblocking assignment in Verilator), so each call is the
  // procedure's body, the formal its actual.
  bool inlined(const task_func* tf) {
    if (tf == nullptr || tf->UhdmType() != uhdmtask ||
        tf->Io_decls() == nullptr)
      return false;
    for (const io_decl* io : *tf->Io_decls())
      if (io->VpiObjectClass() == vpiSignalClass &&
          (io->VpiDirection() != vpiInput || hasWait(tf->Stmt())))
        return true;
    // A wait for of a formal's value: static at each call (the actual's).
    return contains(tf->Stmt(), [&](const any* x) {
      const wait_stmt* w = any_cast<const wait_stmt*>(x);
      if (w == nullptr || w->Timeout() == nullptr) return false;
      return readsFormal(w->Timeout());
    });
  }

  // Whether an expression reads a formal of a subprogram.
  static bool readsFormal(const any* x) {
    if (x == nullptr) return false;
    if (const ref_obj* r = any_cast<const ref_obj*>(x))
      return r->Actual_group() && r->Actual_group()->UhdmType() == uhdmio_decl;
    if (const operation* o = any_cast<const operation*>(x)) {
      if (o->Operands())
        for (const any* y : *o->Operands())
          if (readsFormal(y)) return true;
      return false;
    }
    if (const tf_call* f = any_cast<const tf_call*>(x)) {
      if (f->Tf_call_args())
        for (const any* y : *f->Tf_call_args())
          if (readsFormal(y)) return true;
    }
    return false;
  }

  // The name of a subprogram: its own, but of one of several of that name in
  // its scope (overloaded: SystemVerilog has no overloading), its own and
  // its position among them, name__2.
  std::map<const any*, std::string> m_subNames;
  std::string subName(const any* tf) {
    if (auto it = m_subNames.find(tf); it != m_subNames.end())
      return it->second;
    std::string n(unitName(tf->VpiName()));
    if (size_t dot = n.rfind('.'); dot != std::string::npos)
      n = n.substr(dot + 1);
    std::vector<const any*> same;
    if (const UHDM::instance* sc =
            any_cast<const UHDM::instance*>(tf->VpiParent()))
      if (sc->Task_funcs())
        for (const task_func* o : *sc->Task_funcs())
          if (lower(o->VpiName()) == lower(tf->VpiName())) same.push_back(o);
    std::string r = escaped(n);
    if (same.size() > 1)
      for (size_t k = 0; k < same.size(); k++)
        if (same[k] == tf) r = escaped(n + "__" + std::to_string(k + 1));
    m_subNames[tf] = r;
    return r;
  }

  // A subprogram of the design (not of IEEE or STD, whose calls are
  // translated by what they compute).
  static bool userSub(const any* tf) {
    if (tf == nullptr ||
        (tf->UhdmType() != uhdmfunction && tf->UhdmType() != uhdmtask))
      return false;
    std::string_view full = any_cast<const task_func*>(tf)->VpiFullName();
    return full.substr(0, 5) != "ieee@" && full.substr(0, 4) != "std@";
  }

  // The first word of the source at the object's location.
  std::string wordAt(const any* o) {
    if (o == nullptr || o->VpiLineNo() == 0) return "";
    const std::vector<std::string>& ls = lines(o->VpiFile());
    if (o->VpiLineNo() > ls.size()) return "";
    const std::string& l = ls[o->VpiLineNo() - 1];
    size_t i = o->VpiColumnNo() ? o->VpiColumnNo() - 1 : 0;
    if (i >= l.size()) return "";  // a location of another file
    size_t j = i;
    while (j < l.size() && idChar(l[j])) j++;
    return lower(l.substr(i, j - i));
  }

  // A type or subtype declaration (rather than an anonymous subtype
  // indication): its location is at the keyword.
  bool declaredType(const typespec* ts) {
    if (ts == nullptr) return false;
    auto it = m_declared.find(ts);
    if (it != m_declared.end()) return it->second;
    const std::string w = wordAt(ts);
    bool d = (w == "type" || w == "subtype") && !ts->VpiName().empty();
    // Of a user's file, not of the IEEE packages.
    if (d && ts->VpiFile().find("/pkg/ieee/") != std::string_view::npos)
      d = false;
    m_declared[ts] = d;
    return d;
  }

  // ------------------------------------------------------------------ types
  static const typespec* actualTs(const ref_typespec* r) {
    return r ? r->Actual_typespec() : nullptr;
  }

  // Whether the typespec or one it aliases is named one of `names`.
  static bool named(const typespec* ts,
                    std::initializer_list<std::string_view> names) {
    for (int guard = 0; ts && guard < 16; guard++) {
      for (std::string_view n : names)
        if (ts->VpiName() == n) return true;
      ts = actualTs(ts->Typedef_alias());
    }
    return false;
  }

  // The range of a vector type: of a std_logic or a BIT vector.
  static const range* vecRange(const typespec* ts) {
    const VectorOfrange* rs = nullptr;
    if (const logic_typespec* lt = any_cast<const logic_typespec*>(ts))
      rs = lt->Ranges();
    else if (const bit_typespec* bt = any_cast<const bit_typespec*>(ts))
      rs = bt->Ranges();
    return rs && !rs->empty() ? rs->front() : nullptr;
  }

  Lin linOfRange(const range* r) {
    Lin L = lin(r->Left_expr()), R = lin(r->Right_expr());
    return r->VhpiIsUpP() ? R - L + Lin::of(1) : L - R + Lin::of(1);
  }

  Ty tyOfTs(const typespec* ts, const any* at) {
    Ty t;
    t.ts = ts;
    if (ts == nullptr) return t;
    switch (ts->UhdmType()) {
      case uhdmlogic_typespec: {
        const logic_typespec* lt = any_cast<const logic_typespec*>(ts);
        const typespec* alias = actualTs(ts->Typedef_alias());
        if (alias && alias->UhdmType() == uhdmint_typespec) {
          t.k = Ty::Int;
          t.rangedInt = true;
          t.sign = lt->VpiSigned();
          if (lt->Ranges() && !lt->Ranges()->empty()) {
            t.hasWidth = true;
            t.w = linOfRange(lt->Ranges()->front());
            if (!t.w.isConst() || t.w.c > 32)
              refuse(at,
                     "integer range wider than 32 bits (integer is "
                     "translated to int)");
          }
          return t;
        }
        const bool numeric =
            named(ts, {"unsigned", "signed", "unresolved_unsigned",
                       "unresolved_signed", "u_unsigned", "u_signed"});
        if (lt->Ranges() && !lt->Ranges()->empty()) {
          if (lt->Ranges()->size() != 1)
            refuse(at, "multi-dimensional vector type");
          t.k = Ty::Vec;
          t.hasWidth = true;
          t.w = linOfRange(lt->Ranges()->front());
        } else if (lt->VpiVector() ||
                   named(ts, {"std_logic_vector", "std_ulogic_vector",
                              "unsigned", "signed", "bit_vector"})) {
          t.k = Ty::Vec;
        } else {
          t.k = Ty::Bit;
        }
        t.numeric = numeric;
        t.sign = lt->VpiSigned() ||
                 named(ts, {"signed", "unresolved_signed", "u_signed"});
        return t;
      }
      case uhdmbit_typespec: {
        const bit_typespec* bt = any_cast<const bit_typespec*>(ts);
        if (named(ts, {"boolean"})) {
          t.k = Ty::Bool;
        } else if (bt->Ranges() && !bt->Ranges()->empty()) {
          t.k = Ty::Vec;
          t.hasWidth = true;
          t.w = linOfRange(bt->Ranges()->front());
        } else {
          t.k = Ty::Bit;
        }
        return t;
      }
      case uhdmint_typespec:
      case uhdminteger_typespec:
        t.k = Ty::Int;
        t.sign = true;
        return t;
      case uhdmenum_typespec:
        t.k = Ty::Enum;
        return t;
      case uhdmstruct_typespec:
        t.k = Ty::Rec;
        return t;
      case uhdmarray_typespec:
        t.k = Ty::Arr;
        return t;
      case uhdmstring_typespec:
        t.k = Ty::Str;
        return t;
      // A time: a count of femtoseconds (the unit of every translation).
      case uhdmtime_typespec:
        t.k = Ty::Time;
        t.sign = true;
        return t;
      case uhdmreal_typespec:
        t.k = Ty::Real;
        return t;
      case uhdmbyte_typespec:
        t.k = Ty::Char;
        return t;
      // std.textio's LINE, a string; a file of strings (TEXT), the
      // descriptor of $fopen.
      case uhdmaccess_typespec:
        t.k = lineTs(ts) ? Ty::Str : Ty::Ptr;
        return t;
      case uhdmfile_typespec:
        t.k = Ty::File;
        return t;
      default:
        return t;
    }
  }

  const typespec* objTs(const any* o) {
    if (o == nullptr) return nullptr;
    if (const expr* e = any_cast<const expr*>(o)) {
      if (const typespec* ts = actualTs(e->Typespec())) return ts;
    }
    if (const ports* p = any_cast<const ports*>(o))
      return actualTs(p->Typespec());
    if (const typespec_member* m = any_cast<const typespec_member*>(o))
      return actualTs(m->Typespec());
    if (const io_decl* io = any_cast<const io_decl*>(o)) {
      if (auto it = m_formalTs.find(io); it != m_formalTs.end())
        return it->second;
      return actualTs(io->Typespec());
    }
    return nullptr;
  }

  // The element type of an array / vector type.
  Ty elementTy(const Ty& base, const any* at) {
    Ty t;
    if (base.k == Ty::Str) {
      t.k = Ty::Char;
      return t;
    }
    if (base.k == Ty::Vec) {
      t.k = Ty::Bit;
      return t;
    }
    if (base.k == Ty::Arr) {
      const array_typespec* at2 = any_cast<const array_typespec*>(base.ts);
      if (at2) return tyOfTs(actualTs(at2->Elem_typespec()), at);
    }
    refuse(at, "index of a value that is not an array");
  }

  Ty tyOf(const any* x) {
    if (x == nullptr) return Ty();
    switch (x->UhdmType()) {
      case uhdmref_obj: {
        const ref_obj* r = any_cast<const ref_obj*>(x);
        const any* a = r->Actual_group();
        if (isNow(r)) {
          Ty t;
          t.k = Ty::Time;
          t.sign = true;
          return t;
        }
        if (auto it = m_substActual.find(a); it != m_substActual.end())
          return tyOf(it->second);
        if (a && a->UhdmType() == uhdmenum_const) {
          Ty t;
          t.k = Ty::Enum;
          t.ts = any_cast<const typespec*>(a->VpiParent());
          return t;
        }
        if (a) {
          if (const typespec* ts = objTs(a)) return tyOfTs(ts, x);
          if (a->UhdmType() == uhdmint_var ||
              a->UhdmType() == uhdminteger_var) {
            Ty t;
            t.k = Ty::Int;
            t.sign = true;
            return t;
          }
        }
        return tyOfTs(actualTs(r->Typespec()), x);
      }
      case uhdmbit_select: {
        const bit_select* b = any_cast<const bit_select*>(x);
        const any* a = b->Actual_group();
        return elementTy(tyOfTs(objTs(a), x), x);
      }
      case uhdmpart_select: {
        const part_select* p = any_cast<const part_select*>(x);
        const any* base = p->Actual_group();
        Ty t = tyOfTs(objTs(base), x);
        if (t.k == Ty::Str) return t;  // a string's slice, a string
        if (t.k != Ty::Vec) refuse(x, "slice of a value that is not a vector");
        Lin L = lin(p->Left_range()), R = lin(p->Right_range());
        Lin d = L - R;
        // In the direction of the base.
        const range* br = vecRange(t.ts);
        bool up = br && br->VhpiIsUpP();
        t.w = up ? R - L + Lin::of(1) : L - R + Lin::of(1);
        t.hasWidth = true;
        (void)d;
        return t;
      }
      case uhdmhier_path: {
        const hier_path* h = any_cast<const hier_path*>(x);
        const any* last = h->Path_elems() && !h->Path_elems()->empty()
                              ? h->Path_elems()->back()
                              : nullptr;
        if (const ref_obj* r = any_cast<const ref_obj*>(last)) {
          const typespec* ts = nullptr;
          const any* a = r->Actual_group();
          if (a) ts = objTs(a);
          if (ts == nullptr) ts = actualTs(r->Typespec());
          if (ts) {
            Ty t =
                tyOfTs(ts, a && a->UhdmType() == uhdmtypespec_member ? a : x);
            // The member, then its selection.
            if (last->UhdmType() == uhdmbit_select) return elementTy(t, x);
            if (const part_select* p = any_cast<const part_select*>(last)) {
              Lin L = lin(p->Left_range()), R = lin(p->Right_range());
              const range* br = vecRange(ts);
              bool up = br && br->VhpiIsUpP();
              t.w = up ? R - L + Lin::of(1) : L - R + Lin::of(1);
              t.hasWidth = true;
              t.ts = nullptr;
            }
            return t;
          }
        }
        refuse(x, "selected name whose type is not known");
      }
      case uhdmparameter: {
        return tyOfTs(objTs(x), x);
      }
      case uhdmconstant: {
        const constant* c = any_cast<const constant*>(x);
        Ty t;
        std::string_view d = c->VpiDecompile();
        if (d.size() == 3 && d[0] == '\'' && d[2] == '\'' &&
            c->VpiSize() == 8) {
          t.k = Ty::Char;  // of CHARACTER (a bit's is of size 1)
        } else if (d.size() == 3 && d[0] == '\'' && d[2] == '\'') {
          t.k = Ty::Bit;
        } else if (!d.empty() && d.front() == '"') {
          t.k = Ty::Vec;
          t.hasWidth = true;
          t.w = Lin::of(static_cast<int64_t>(d.size()) - 2);
        } else if (c->VpiConstType() == vpiBinaryConst ||
                   c->VpiConstType() == vpiHexConst ||
                   c->VpiConstType() == vpiOctConst) {
          t.k = Ty::Vec;
          if (c->VpiSize() > 0) {
            t.hasWidth = true;
            t.w = Lin::of(c->VpiSize());
          }
        } else if (c->VpiConstType() == vpiTimeConst) {
          t.k = Ty::Time;
          t.sign = true;
        } else if (c->VpiConstType() == vpiRealConst) {
          t.k = Ty::Real;
        } else {
          t.k = Ty::Int;
          t.sign = true;
        }
        if (const typespec* ts = actualTs(c->Typespec())) {
          Ty d2 = tyOfTs(ts, x);
          if (d2.k == Ty::Bool) return d2;
        }
        return t;
      }
      case uhdmoperation: {
        const operation* o = any_cast<const operation*>(x);
        if (o->VpiOpType() == vpiVhdlDerefOp ||
            o->VpiOpType() == vpiVhdlNewOp) {
          const std::vector<const any*> v = operands(o);
          Ty t;
          if (o->VpiOpType() == vpiVhdlDerefOp && v.size() == 1 &&
              !lineTs(objTs(target(v[0])))) {
            const Ty pt = tyOrUnknown(v[0]);
            if (pt.k == Ty::Ptr && ptrTs(pt.ts))
              return tyOfTs(pointee(pt.ts), x);
          }
          if (o->VpiOpType() == vpiVhdlNewOp) {
            const typespec* ts = actualTs(o->Typespec());
            if (ts && tyOfTs(ts, x).k != Ty::Str && !named(ts, {"string"})) {
              t.k = Ty::Ptr;
              t.ts = ptrFor(ts, x, nullptr, false);
              return t;
            }
          }
          if (o->VpiOpType() == vpiVhdlNewOp ||
              (v.size() == 1 && lineTs(objTs(target(v[0])))))
            t.k = Ty::Str;
          return t;
        }
        return tyOfOp(o);
      }
      case uhdmfunc_call: {
        const func_call* f = any_cast<const func_call*>(x);
        return tyOfCall(f);
      }
      case uhdmattribute_name: {
        const attribute_name* an = any_cast<const attribute_name*>(x);
        const std::string n = lower(x->VpiName());
        Ty t;
        if (an->Arguments() && an->Arguments()->size() == 1 &&
            (n == "val" || n == "succ" || n == "pred" || n == "leftof" ||
             n == "rightof"))
          if (const typespec* ts = attrPrefixTs(an)) return tyOfTs(ts, x);
        t.k = n == "ascending" ? Ty::Bool : Ty::Int;
        t.sign = t.k == Ty::Int;
        return t;
      }
      default:
        break;
    }
    if (const expr* e = any_cast<const expr*>(x))
      if (const typespec* ts = actualTs(e->Typespec())) return tyOfTs(ts, x);
    return Ty();
  }

  // The type of an expression, Unknown where tyOf would refuse it.
  Ty tyOrUnknown(const any* x) {
    try {
      return tyOf(x);
    } catch (const VhdlToSv::Refusal&) {
      return Ty();
    }
  }

  std::vector<const any*> operands(const operation* o) {
    std::vector<const any*> v;
    if (o->Operands())
      for (const any* a : *o->Operands()) v.push_back(a);
    return v;
  }

  // The width of the VHDL result of a binary vector arithmetic.
  Ty arithTy(const any* at, const Ty& a, const Ty& b, int op) {
    Ty t;
    if (a.k == Ty::Int && b.k == Ty::Int) {
      t.k = Ty::Int;
      t.sign = true;
      return t;
    }
    // TIME: + - mod rem of times; * and / by an integer or a real; a time /
    // a time, an integer.
    if (a.k == Ty::Time || b.k == Ty::Time) {
      auto num = [](const Ty& x) { return x.k == Ty::Int || x.k == Ty::Real; };
      const bool ok =
          ((op == vpiAddOp || op == vpiSubOp || op == vpiModOp ||
            op == vpiVhdlModOp) &&
           a.k == b.k) ||
          (op == vpiMultOp && (num(a) || num(b))) ||
          (op == vpiDivOp && (num(b) || b.k == Ty::Time) && a.k == Ty::Time);
      if (!ok) refuse(at, "arithmetic of a time other than by a number");
      t.k = op == vpiDivOp && b.k == Ty::Time ? Ty::Int : Ty::Time;
      t.sign = true;
      return t;
    }
    // REAL: + - * / of reals (an integer literal, of universal_integer, is
    // exact as a real).
    if (a.k == Ty::Real || b.k == Ty::Real) {
      if (op == vpiModOp || op == vpiVhdlModOp ||
          (a.k != Ty::Real && a.k != Ty::Int) ||
          (b.k != Ty::Real && b.k != Ty::Int))
        refuse(at, "arithmetic of a real and a value that is not a number");
      t.k = Ty::Real;
      return t;
    }
    const Ty& v = a.k == Ty::Vec ? a : b;
    if (v.k != Ty::Vec || !v.numeric || !v.hasWidth)
      refuse(at, "arithmetic on a value that is not a sized unsigned / signed");
    const Ty& o = a.k == Ty::Vec ? b : a;
    if (o.k == Ty::Vec && (!o.numeric || !o.hasWidth || o.sign != v.sign))
      refuse(at, "arithmetic on mixed or unsized vectors");
    if (o.k != Ty::Vec && o.k != Ty::Int)
      refuse(at, "arithmetic on an operand that is not a number");
    t = v;
    t.ts = nullptr;
    if (op == vpiMultOp) {
      t.w = o.k == Ty::Vec ? a.w + b.w : v.w + v.w;
    } else if (op == vpiVhdlModOp) {
      t.w = o.k == Ty::Vec ? b.w : v.w;
    } else if (op == vpiDivOp || op == vpiModOp) {
      t.w = a.k == Ty::Vec ? a.w : b.w;
    } else if (o.k == Ty::Vec && !(a.w == b.w)) {
      Lin d = a.w - b.w;
      if (!d.isConst())
        refuse(at, "arithmetic on vectors whose widths cannot be ordered");
      t.w = d.c >= 0 ? a.w : b.w;
    }
    return t;
  }

  Ty tyOfOp(const operation* o) {
    std::vector<const any*> ops = operands(o);
    const int op = o->VpiOpType();
    Ty t;
    switch (op) {
      case vpiEqOp:
      case vpiNeqOp:
      case vpiLtOp:
      case vpiLeOp:
      case vpiGtOp:
      case vpiGeOp:
      case vpiLogAndOp:
      case vpiLogOrOp:
      case vpiNotOp:
        t.k = Ty::Bool;
        return t;
      case vpiAddOp:
      case vpiSubOp:
      case vpiMultOp:
      case vpiDivOp:
      case vpiModOp:
      case vpiVhdlModOp:
        return arithTy(o, tyOf(ops.at(0)), tyOf(ops.at(1)), op);
      case vpiAbsOp: {
        Ty a = tyOf(ops.at(0));
        if (a.k == Ty::Time || a.k == Ty::Real) return a;
        t.k = Ty::Int;
        t.sign = true;
        return t;
      }
      case vpiPowerOp:
        t.k = Ty::Int;
        t.sign = true;
        return t;
      case vpiMinusOp:
      case vpiPlusOp:
      case vpiBitNegOp:
        return tyOf(ops.at(0));
      case vpiUnaryAndOp:
      case vpiUnaryNandOp:
      case vpiUnaryOrOp:
      case vpiUnaryNorOp:
      case vpiUnaryXorOp:
      case vpiUnaryXNorOp:
        t.k = Ty::Bit;
        return t;
      case vpiBitAndOp:
      case vpiBitOrOp:
      case vpiBitXorOp:
      case vpiBitXnorOp:
      case vpiBitNandOp:
      case vpiBitNorOp: {
        Ty a = tyOf(ops.at(0));
        if (a.k == Ty::Bit) {
          Ty b = tyOf(ops.at(1));
          if (b.k == Ty::Vec) return b;
        }
        return a;
      }
      case vpiLShiftOp:
      case vpiRShiftOp:
      case vpiArithLShiftOp:
      case vpiArithRShiftOp:
        return tyOf(ops.at(0));
      case vpiConcatOp: {
        t.k = Ty::Vec;
        t.hasWidth = true;
        // Of unsigned vectors and bits: an unsigned, the type of its
        // vector operands, as the SystemVerilog concatenation (one of
        // signed ones stays untyped: it would not be signed here).
        int numeric = 0, sign = 0, vecs = 0;
        for (const any* a : ops) {
          Ty e = tyOf(a);
          if (e.k == Ty::Bit) {
            t.w = t.w + Lin::of(1);
          } else if (e.k == Ty::Vec && e.hasWidth) {
            t.w = t.w + e.w;
            vecs++;
            numeric += e.numeric;
            sign += e.sign;
          } else {
            refuse(o,
                   "concatenation of an operand that is not a bit or a "
                   "sized vector");
          }
        }
        if (vecs > 0 && numeric == vecs && sign == 0) t.numeric = true;
        return t;
      }
      case vpiConditionOp:
        return tyOf(ops.at(1));
      case vpiCastOp: {
        Ty inner = tyOf(ops.at(0));
        Ty to = tyOfTs(actualTs(o->Typespec()), o);
        if (to.k == Ty::Vec && !to.hasWidth && inner.hasWidth) {
          to.hasWidth = true;
          to.w = inner.w;
        }
        if (to.k == Ty::Int && inner.k == Ty::Int) return inner;
        return to;
      }
      case vpiAssignmentPatternOp:
        return tyOfTs(actualTs(o->Typespec()), o);
      default:
        break;
    }
    refuse(o, "operation " + std::to_string(op));
  }

  // ---------------------------------------------- sv2vhd_pkg, read back
  // The package -sv2vhd writes beside its translations: recognized by its
  // text, SvToVhdl::supportPackage() exactly, it translates to nothing,
  // and a call of one of its functions is the SystemVerilog expression of
  // the same value, X and Z bits included.  A package of that name of
  // another text is translated as any other (its subprograms refused).
  bool isSupportFile(std::string_view file) {
    auto it = m_support.find(std::string(file));
    if (it != m_support.end()) return it->second;
    std::ifstream in{std::string(file), std::ios::binary};
    std::string text((std::istreambuf_iterator<char>(in)),
                     std::istreambuf_iterator<char>());
    const bool same =
        in.good() || in.eof() ? text == SvToVhdl::supportPackage() : false;
    m_support.emplace(std::string(file), same);
    return same;
  }

  bool isSupportPackage(const package* p) {
    return lower(unitName(p->VpiName())) == "sv2vhd_pkg" &&
           isSupportFile(p->VpiFile());
  }

  // The function of the support package a call calls (`sv_u`), or "".
  std::string supportFunction(const func_call* f) {
    const function* fn = f->Function();
    if (fn == nullptr) return "";
    std::string full = lower(fn->VpiFullName());
    const size_t at = full.find('@');
    if (at != std::string::npos) full = full.substr(at + 1);
    const std::string pre = "sv2vhd_pkg.";
    if (full.compare(0, pre.size(), pre) != 0) return "";
    if (!isSupportFile(fn->VpiFile())) return "";
    return full.substr(pre.size());
  }

  // The type of the first parameter of the function a call calls: of the
  // overloads of sv_u (a vector, a std_logic, a boolean) and of the
  // relations (unsigned, integer).
  Ty supportParam(const func_call* f) {
    const function* fn = f->Function();
    if (fn && fn->Io_decls() && !fn->Io_decls()->empty())
      return tyOfTs(actualTs(fn->Io_decls()->front()->Typespec()), f);
    return Ty();
  }

  static Ty unsignedOf(const Lin& w) {
    Ty t;
    t.k = Ty::Vec;
    t.numeric = true;
    t.hasWidth = true;
    t.w = w;
    return t;
  }

  std::vector<const any*> supportArgs(const func_call* f, const std::string& fn,
                                      size_t n) {
    std::vector<const any*> args;
    if (f->Tf_call_args())
      for (const any* a : *f->Tf_call_args()) args.push_back(a);
    if (args.size() != n)
      refuse(f, "call of " + fn + " of " + std::to_string(args.size()) +
                    " arguments");
    return args;
  }

  // The width of a vector argument.
  Lin supportWidth(const func_call* f, const std::string& fn, const any* a) {
    Ty t = tyOf(a);
    if (t.k != Ty::Vec || !t.hasWidth)
      refuse(f, "call of " + fn + " of a value that is not a sized vector");
    if (t.w.isConst() && t.w.c < 1)
      refuse(f, "call of " + fn + " of a null vector");
    return t.w;
  }

  // A count: of sv_rep a constant, of sv_int / sv_intu a width (of
  // generics too); at least 1.
  Lin supportCount(const func_call* f, const std::string& fn, const any* a) {
    const Lin n = lin(a);
    if (n.isConst() ? n.c < 1 : fn == "sv_rep")
      refuse(f, "call of " + fn +
                    " of a count that is not a constant of "
                    "at least 1");
    return n;
  }

  // The number of arguments of each function, and whether its first is
  // a vector.
  static const std::map<std::string, size_t>& supportArity() {
    static const std::map<std::string, size_t> m = {
        {"sv_u", 1},      {"sv_int", 2},  {"sv_intu", 2}, {"sv_true", 1},
        {"sv_bit", 1},    {"sv_2s", 1},   {"sv_sel", 3},  {"sv_truth", 1},
        {"sv_is1", 1},    {"sv_lnot", 1}, {"sv_land", 2}, {"sv_lor", 2},
        {"sv_eq", 2},     {"sv_ne", 2},   {"sv_ceq", 2},  {"sv_cne", 2},
        {"sv_lt", 2},     {"sv_le", 2},   {"sv_gt", 2},   {"sv_ge", 2},
        {"sv_lts", 2},    {"sv_les", 2},  {"sv_gts", 2},  {"sv_ges", 2},
        {"sv_and", 1},    {"sv_or", 1},   {"sv_xor", 1},  {"sv_neg", 1},
        {"sv_div", 2},    {"sv_divs", 2}, {"sv_mod", 2},  {"sv_mods", 2},
        {"sv_shl", 2},    {"sv_shr", 2},  {"sv_sra", 2},  {"sv_rep", 2},
        {"sv_bitsel", 2}, {"sv_in", 2},   {"sv_clog2", 1}};
    return m;
  }

  // The relations of two vectors: their operators.
  static const std::map<std::string, std::string>& supportRelations() {
    static const std::map<std::string, std::string> m = {
        {"sv_eq", "=="}, {"sv_ne", "!="}, {"sv_lt", "<"},  {"sv_le", "<="},
        {"sv_gt", ">"},  {"sv_ge", ">="}, {"sv_lts", "<"}, {"sv_les", "<="},
        {"sv_gts", ">"}, {"sv_ges", ">="}};
    return m;
  }

  std::vector<const any*> supportCall(const func_call* f, std::string& fn) {
    fn = supportFunction(f);
    size_t n = 0;
    if (fn == "sv_known") {
      n = f->Tf_call_args() ? f->Tf_call_args()->size() : 0;
      if (n != 1 && n != 2) n = 1;
    } else {
      auto it = supportArity().find(fn);
      if (it == supportArity().end())
        refuse(f, "call of " + fn + " of the support package sv2vhd_pkg");
      n = it->second;
    }
    return supportArgs(f, fn, n);
  }

  Ty supportTy(const func_call* f) {
    std::string fn;
    std::vector<const any*> args = supportCall(f, fn);
    Ty t;
    const Ty p = supportParam(f);
    if (fn == "sv_u") {
      if (p.k == Ty::Vec) return unsignedOf(supportWidth(f, fn, args[0]));
      return unsignedOf(Lin::of(1));
    }
    if (fn == "sv_int" || fn == "sv_intu")
      return unsignedOf(supportCount(f, fn, args[1]));
    if (fn == "sv_2s" || fn == "sv_neg" || fn == "sv_div" || fn == "sv_divs" ||
        fn == "sv_mod" || fn == "sv_mods" || fn == "sv_shl" || fn == "sv_shr" ||
        fn == "sv_sra")
      return unsignedOf(supportWidth(f, fn, args[0]));
    if (fn == "sv_sel") return unsignedOf(supportWidth(f, fn, args[1]));
    if (fn == "sv_rep") {
      const Lin n = supportCount(f, fn, args[1]);
      return unsignedOf(supportWidth(f, fn, args[0]).scaled(n.c));
    }
    if (supportRelations().count(fn) || fn == "sv_ceq" || fn == "sv_cne") {
      if (p.k == Ty::Int) {
        t.k = Ty::Bool;
        return t;
      }
      return unsignedOf(Lin::of(1));
    }
    if (fn == "sv_truth" || fn == "sv_lnot" || fn == "sv_land" ||
        fn == "sv_lor" || fn == "sv_and" || fn == "sv_or" || fn == "sv_xor")
      return unsignedOf(Lin::of(1));
    if (fn == "sv_true" || fn == "sv_is1" || fn == "sv_in" ||
        fn == "sv_known") {
      t.k = Ty::Bool;
      return t;
    }
    if (fn == "sv_bit" || fn == "sv_bitsel") {
      t.k = Ty::Bit;
      return t;
    }
    // sv_clog2
    t.k = Ty::Int;
    t.sign = true;
    return t;
  }

  // Of an expression, whether a bit is X or Z: `(^x) === 1'bx`.
  static std::string anyUnknown(const std::string& x) {
    return "((^" + x + ") === 1'bx)";
  }

  std::string supportEx(const func_call* f) {
    std::string fn;
    std::vector<const any*> args = supportCall(f, fn);
    const Ty p = supportParam(f);
    // A vector argument at its width, unsigned.
    auto w = [&](size_t i) { return supportWidth(f, fn, args[i]); };
    auto v = [&](size_t i) {
      return "$unsigned(" + sizeCast(w(i), ex(args[i])) + ")";
    };
    // Its rightmost bit, x(x'right).
    auto low = [&](size_t i) { return "1'(" + v(i) + ")"; };
    auto sameWidth = [&]() {
      const Lin d = w(0) - w(1);
      if (!d.isConst())
        refuse(f, "call of " + fn +
                      " of vectors whose widths cannot be "
                      "compared");
      return d.c == 0;
    };
    if (fn == "sv_u") {
      if (p.k == Ty::Vec) return v(0);
      if (p.k == Ty::Bool) return "((" + ex(args[0]) + ") ? 1'b1 : 1'b0)";
      return "(" + ex(args[0]) + ")";
    }
    // The low n bits of the two's complement, sign extended past 32.
    if (fn == "sv_int")
      return "$unsigned(" +
             sizeCast(supportCount(f, fn, args[1]), intOperand(args[0])) + ")";
    // Its 32 bits, zero extended.
    if (fn == "sv_intu")
      return sizeCast(supportCount(f, fn, args[1]),
                      "$unsigned(" + intOperand(args[0]) + ")");
    if (fn == "sv_true") return "((|" + v(0) + ") === 1'b1)";
    if (fn == "sv_bit") return low(0);
    if (fn == "sv_2s") {
      // A cast to a 2-state type: an X or Z bit is 0 (6.24.1).
      const Lin n = w(0);
      if (!n.isConst() || n.c > 64)
        refuse(f, "call of sv_2s of a vector of more than 64 bits");
      return "$unsigned(" + sizeCast(n, "longint'(" + v(0) + ")") + ")";
    }
    if (fn == "sv_sel") {
      // An X or Z condition merges the two, bit by bit, as ?: does.
      const Lin d = w(1) - w(2);
      if (!d.isConst() || d.c != 0)
        refuse(f, "call of sv_sel of values not of one width");
      return "(" + low(0) + " ? " + v(1) + " : " + v(2) + ")";
    }
    if (fn == "sv_truth") return "(|" + v(0) + ")";
    if (fn == "sv_is1") return "(" + low(0) + " === 1'b1)";
    if (fn == "sv_lnot") return "(!" + low(0) + ")";
    if (fn == "sv_land") return "(" + low(0) + " && " + low(1) + ")";
    if (fn == "sv_lor") return "(" + low(0) + " || " + low(1) + ")";
    if (auto it = supportRelations().find(fn); it != supportRelations().end()) {
      if (p.k == Ty::Int)
        return "(" + intOperand(args[0]) + " " + it->second + " " +
               intOperand(args[1]) + ")";
      // X when a bit of either is X or Z, as the function tests first.
      const bool sign = fn.size() == 6;  // sv_lts, sv_les, ...
      const std::string a = sign ? "$signed(" + v(0) + ")" : v(0);
      const std::string b = sign ? "$signed(" + v(1) + ")" : v(1);
      return "(" + anyUnknown("{" + v(0) + ", " + v(1) + "}") +
             " ? 1'bx : " + a + " " + it->second + " " + b + ")";
    }
    if (fn == "sv_ceq" || fn == "sv_cne") {
      const bool eq = fn == "sv_ceq";
      if (p.k == Ty::Int)
        return "(" + intOperand(args[0]) + (eq ? " == " : " != ") +
               intOperand(args[1]) + ")";
      // Arrays of two lengths are not equal.
      if (!sameWidth()) return eq ? "1'b0" : "1'b1";
      return "(" + v(0) + (eq ? " === " : " !== ") + v(1) + ")";
    }
    if (fn == "sv_and") return "(&" + v(0) + ")";
    if (fn == "sv_or") return "(|" + v(0) + ")";
    if (fn == "sv_xor") return "(^" + v(0) + ")";
    if (fn == "sv_neg") return sizeCast(w(0), "-" + v(0));
    if (fn == "sv_div") return sizeCast(w(0), v(0) + " / " + v(1));
    if (fn == "sv_mod") return sizeCast(w(0), v(0) + " % " + v(1));
    if (fn == "sv_divs" || fn == "sv_mods")
      return "$unsigned(" +
             sizeCast(w(0), "$signed(" + v(0) + ")" +
                                (fn == "sv_divs" ? " / " : " % ") + "$signed(" +
                                v(1) + ")") +
             ")";
    if (fn == "sv_shl" || fn == "sv_shr") {
      // A count of an X or Z bit: zeros (`n < x'length` is false).
      return "(" + anyUnknown(v(1)) + " ? " + sizeCast(w(0), "0") + " : " +
             sizeCast(w(0), v(0) + (fn == "sv_shl" ? " << " : " >> ") + v(1)) +
             ")";
    }
    if (fn == "sv_sra") {
      // Of an X or Z count, the sign bit everywhere.
      const Lin n = w(0);
      return "(" + anyUnknown(v(1)) + " ? $unsigned(" +
             sizeCast(n,
                      "$signed(" + v(0) + ") >>> " + (n - Lin::of(1)).str()) +
             ") : $unsigned(" +
             sizeCast(n, "$signed(" + v(0) + ") >>> " + v(1)) + "))";
    }
    if (fn == "sv_rep")
      return "{" + supportCount(f, fn, args[1]).str() + "{" + v(0) + "}}";
    if (fn == "sv_known") {
      if (args.size() == 2)
        return "(!" + anyUnknown("{" + v(0) + ", " + v(1) + "}") + ")";
      return "(!" + anyUnknown(v(0)) + ")";
    }
    if (fn == "sv_bitsel" || fn == "sv_in") {
      // Of a vector of the design: its index range is the SystemVerilog
      // one, a bit beyond it reads X.
      const ref_obj* r = any_cast<const ref_obj*>(args[0]);
      const Ty t = tyOf(args[0]);
      const logic_typespec* lt = any_cast<const logic_typespec*>(t.ts);
      if (r == nullptr || t.k != Ty::Vec || lt == nullptr ||
          lt->Ranges() == nullptr || lt->Ranges()->size() != 1)
        refuse(f, "call of " + fn +
                      " of a value that is not a vector of "
                      "the design");
      if (fn == "sv_bitsel") return refName(r) + "[" + v(1) + "]";
      const range* rg = lt->Ranges()->front();
      const bool up = rg->VhpiIsUpP();
      const any* lo = up ? rg->Left_expr() : rg->Right_expr();
      const any* hi = up ? rg->Right_expr() : rg->Left_expr();
      return "(!" + anyUnknown(v(1)) + " && " + v(1) + " <= " + intOperand(hi) +
             " && " + v(1) + " >= " + intOperand(lo) + ")";
    }
    // sv_clog2: 0 of a value of at most 1, as the loop of the function.
    const std::string a = intOperand(args[0]);
    return "((" + a + ") <= 1 ? 0 : $clog2(" + a + "))";
  }

  // The IEEE function of a call: "numeric_std.resize", or "" for another.
  static std::string ieeeFunction(const func_call* f) {
    const function* fn = f->Function();
    if (fn == nullptr) return "";
    std::string_view full = fn->VpiFullName();
    if (full.substr(0, 5) != "ieee@") return "";
    return std::string(full.substr(5));
  }

  // maximum / minimum: numeric_std's MAXIMUM / MINIMUM (which -sv2vhd's
  // widths call), or the predefined one (VHDL-2008 5.2.6, of no body),
  // or "".
  static std::string minMaxName(const func_call* f) {
    const std::string fn = ieeeFunction(f);
    if (fn == "numeric_std.maximum" || fn == "numeric_std.minimum")
      return fn.substr(12);
    if (f->Function() == nullptr) {
      const std::string n = lower(f->VpiName());
      if (n == "maximum" || n == "minimum") return n;
    }
    return "";
  }

  // The same, of two integers only: numeric_std's overloads of unsigned or
  // signed values, and the predefined ones of arrays, are not.
  std::string minMax(const func_call* f) {
    std::string n = minMaxName(f);
    if (n.empty() || !f->Tf_call_args() || f->Tf_call_args()->size() != 2)
      return "";
    for (const any* a : *f->Tf_call_args())
      if (tyOf(a).k != Ty::Int) return "";
    return n;
  }

  Ty tyOfCall(const func_call* f) {
    if (!supportFunction(f).empty()) return supportTy(f);
    if (f->Function() == nullptr && lower(f->VpiName()) == "endfile") {
      Ty t;
      t.k = Ty::Bool;
      return t;
    }
    if (userSub(f->Function())) {
      const function* fn = f->Function();
      const typespec* rts = objTs(fn->Return());
      if (unconstrainedTs(rts)) {
        // Of the value of the specialization for this call.
        specialize(fn, f);
        return m_lastSpecRet.ty;
      }
      return tyOfTs(rts, f);
    }
    const std::string fn = ieeeFunction(f);
    std::vector<const any*> args;
    if (f->Tf_call_args())
      for (const any* a : *f->Tf_call_args()) args.push_back(a);
    Ty t;
    if (fn == "numeric_std.to_unsigned" || fn == "numeric_std.to_signed") {
      t.k = Ty::Vec;
      t.numeric = true;
      t.sign = fn == "numeric_std.to_signed";
      t.hasWidth = true;
      t.w = lin(args.at(1));
      return t;
    }
    if (fn == "numeric_std.resize") {
      t = tyOf(args.at(0));
      t.ts = nullptr;
      t.hasWidth = true;
      t.w = lin(args.at(1));
      return t;
    }
    if (fn == "numeric_std.to_integer") {
      t.k = Ty::Int;
      t.sign = true;
      return t;
    }
    if (fn == "numeric_std.shift_left" || fn == "numeric_std.shift_right") {
      t = tyOf(args.at(0));
      return t;
    }
    if (fn == "std_logic_1164.rising_edge" ||
        fn == "std_logic_1164.falling_edge") {
      t.k = Ty::Bool;
      return t;
    }
    if (!minMax(f).empty()) {
      t.k = Ty::Int;
      t.sign = true;
      return t;
    }
    if (!minMaxName(f).empty())
      refuse(f, "call of " + std::string(f->VpiName()) +
                    " of values that are not two integers");
    refuse(f, "call of " + std::string(f->VpiName()));
  }

  // --------------------------------------------------------------- widths
  Lin lin(const any* x) {
    if (x == nullptr) return Lin::of(0);
    if (const constant* c = any_cast<const constant*>(x)) {
      int64_t v;
      if (intValue(c, v)) return Lin::of(v);
    }
    if (const operation* o = any_cast<const operation*>(x)) {
      std::vector<const any*> ops = operands(o);
      switch (o->VpiOpType()) {
        case vpiAddOp:
          return lin(ops.at(0)) + lin(ops.at(1));
        case vpiSubOp:
          return lin(ops.at(0)) - lin(ops.at(1));
        case vpiMinusOp:
          return lin(ops.at(0)).scaled(-1);
        case vpiMultOp: {
          Lin a = lin(ops.at(0)), b = lin(ops.at(1));
          if (a.isConst()) return b.scaled(a.c);
          if (b.isConst()) return a.scaled(b.c);
          break;
        }
        default:
          break;
      }
    }
    if (const ref_obj* r = any_cast<const ref_obj*>(x))
      if (const parameter* p = any_cast<const parameter*>(r->Actual_group()))
        return Lin::atom(declName(p));
    // maximum / minimum of two widths that differ by a constant.
    if (const func_call* f = any_cast<const func_call*>(x)) {
      const std::string fn = minMax(f);
      if (!fn.empty() && f->Tf_call_args() && f->Tf_call_args()->size() == 2) {
        const Lin a = lin(f->Tf_call_args()->at(0));
        const Lin b = lin(f->Tf_call_args()->at(1));
        const Lin d = a - b;
        if (d.isConst()) return (d.c >= 0) == (fn == "maximum") ? a : b;
      }
    }
    return Lin::atom("(" + ex(x) + ")");
  }

  static bool intValue(const constant* c, int64_t& v) {
    std::string_view d = c->VpiDecompile();
    if (d.empty()) return false;
    if (c->VpiConstType() != vpiDecConst && c->VpiConstType() != vpiIntConst &&
        c->VpiConstType() != vpiUIntConst)
      return false;
    try {
      size_t n = 0;
      v = std::stoll(std::string(d), &n);
      return n == d.size();
    } catch (...) {
      return false;
    }
  }

  // ---------------------------------------------------------- expressions
  // A literal or character as a SystemVerilog value.
  std::string literal(const constant* c, const Ty* want = nullptr) {
    std::string_view d = c->VpiDecompile();
    // l := null of a line: the empty string.
    if (want && want->k == Ty::Str && lower(d) == "null") return "\"\"";
    // A character literal of a CHARACTER: its position.
    if (want && want->k == Ty::Char && d.size() == 3 && d[0] == '\'' &&
        d[2] == '\'')
      return "8'd" + std::to_string(static_cast<unsigned char>(d[1]));
    if (lower(d) == "null" &&
        (want == nullptr || want->k == Ty::Ptr || want->k == Ty::Unknown))
      return "null";
    if (want && want->k == Ty::Str && d.size() >= 2 && d.front() == '"' &&
        d.back() == '"') {
      std::string r = "\"";
      std::string body(d.substr(1, d.size() - 2));
      for (size_t i = 0; i < body.size(); i++) {
        if (body[i] == '"' && i + 1 < body.size() && body[i + 1] == '"') {
          r += "\\\"";
          i++;
        } else if (body[i] == '\\') {
          r += "\\\\";
        } else {
          r += body[i];
        }
      }
      return r + "\"";
    }
    if (d.size() == 3 && d[0] == '\'' && d[2] == '\'') {
      switch (d[1]) {
        case '0':
          return "1'b0";
        case '1':
          return "1'b1";
        case 'X':
        case 'x':
          return "1'bx";
        case 'Z':
        case 'z':
          return "1'bz";
        default:
          refuse(c, "std_logic value " + std::string(d) +
                        " (U, W, L, H and - have no SystemVerilog value)");
      }
    }
    if (!d.empty() && d.front() == '"' && d.back() == '"') {
      std::string bits(d.substr(1, d.size() - 2));
      for (char ch : bits) {
        if (ch == 'U' || ch == 'W' || ch == 'L' || ch == 'H' || ch == '-' ||
            ch == 'u' || ch == 'w' || ch == 'l' || ch == 'h')
          refuse(c, "std_logic value '" + std::string(1, ch) +
                        "' (U, W, L, H and - have no SystemVerilog value)");
        if (ch != '0' && ch != '1' && ch != 'X' && ch != 'x' && ch != 'Z' &&
            ch != 'z')
          refuse(c, "string literal " + std::string(d));
      }
      if (bits.empty()) refuse(c, "null array literal");
      return std::to_string(bits.size()) + "'b" + lower(bits);
    }
    if (c->VpiConstType() == vpiBinaryConst ||
        c->VpiConstType() == vpiHexConst || c->VpiConstType() == vpiOctConst) {
      // VpiDecompile: as SystemVerilog writes it, `8'b...`, `8'hFF`.
      if (d.find('\'') != std::string_view::npos) {
        std::string s(d);
        for (char ch : s)
          if (ch == 'U' || ch == 'W' || ch == 'L' || ch == 'H' || ch == '-')
            refuse(c, "std_logic value in " + s);
        return s;
      }
      std::string_view v = c->VpiValue();
      if (v.substr(0, 4) == "BIN:" && c->VpiSize() > 0)
        return std::to_string(c->VpiSize()) + "'b" + std::string(v.substr(4));
      if (v.substr(0, 4) == "HEX:" && c->VpiSize() > 0)
        return std::to_string(c->VpiSize()) + "'h" + std::string(v.substr(4));
      refuse(c, "bit string literal " + std::string(d));
    }
    if (c->VpiConstType() == vpiRealConst) return realLiteral(c);
    if (c->VpiConstType() == vpiStringConst) refuse(c, "string literal");
    if (c->VpiConstType() == vpiTimeConst) {
      int64_t fs;
      if (!timeFs(c, fs)) refuse(c, "physical literal " + std::string(d));
      return fsLiteral(fs);
    }
    int64_t v;
    if (intValue(c, v)) {
      // A value of an enumeration (a folded constant): its literal, by its
      // position.
      if (want && want->k == Ty::Enum)
        if (const enum_typespec* et =
                any_cast<const enum_typespec*>(want->ts)) {
          if (et->Enum_consts() == nullptr || v < 0 ||
              v >= static_cast<int64_t>(et->Enum_consts()->size()))
            refuse(c, "enumeration value " + std::to_string(v) +
                          " out of its type");
          return qualName(et->Enum_consts()->at(v));
        }
      return intLiteral(c, v);
    }
    if (const typespec* ts = actualTs(c->Typespec()))
      if (named(ts, {"boolean"})) return d == "1" ? "1'b1" : "1'b0";
    if (d == "1" || d == "0") return std::string(d);
    refuse(c, "literal " + std::string(d));
  }

  // An integer literal, of an int.
  std::string intLiteral(const any* at, int64_t v) {
    if (v < INT32_MIN || v > INT32_MAX)
      refuse(at, "integer value " + std::to_string(v) +
                     " beyond 32 bits (integer is translated to int)");
    return std::to_string(v);
  }

  // Whether an expression is static: literals, generics and constants, and
  // operations of them.
  bool isStatic(const any* x) {
    if (x == nullptr) return false;
    if (x->UhdmType() == uhdmconstant) return true;
    if (const ref_obj* r = any_cast<const ref_obj*>(x))
      return x->UhdmType() == uhdmref_obj &&
             any_cast<const parameter*>(r->Actual_group()) != nullptr;
    if (const operation* o = any_cast<const operation*>(x)) {
      std::vector<const any*> ops = operands(o);
      return std::all_of(ops.begin(), ops.end(),
                         [this](const any* a) { return isStatic(a); });
    }
    return false;
  }

  // The selection of a slice of a vector of type `ts`: [l:r] of static
  // bounds; [low +: width] of a constant width otherwise (the lowest index
  // in the vector's direction).
  std::string slice(const part_select* p, const typespec* ts) {
    const range* vr0 = vecRange(ts);
    if (isStatic(p->Left_range()) && isStatic(p->Right_range())) {
      // A slice runs in the direction of its vector: bounds the other way
      // round make a null slice, which SystemVerilog has not.
      int64_t l, r, vl, vr;
      if (vr0 && constEval(p->Left_range(), l) &&
          constEval(p->Right_range(), r)) {
        bool up = vr0->VhpiIsUpP();
        if (constEval(vr0->Left_expr(), vl) &&
            constEval(vr0->Right_expr(), vr) && vl != vr)
          up = vl < vr;
        if (up ? l > r : l < r) refuse(p, "null slice");
      }
      return "[" + intOperand(p->Left_range()) + ":" +
             intOperand(p->Right_range()) + "]";
    }
    if (vr0 == nullptr)
      refuse(p, "slice of a value whose direction is not known");
    const bool up = vr0->VhpiIsUpP();
    Lin L = lin(p->Left_range()), R = lin(p->Right_range());
    Lin w = up ? R - L + Lin::of(1) : L - R + Lin::of(1);
    if (!w.isConst() || w.c <= 0)
      refuse(p,
             "slice whose bounds are not static and whose length is not "
             "constant");
    return "[" + intOperand(up ? p->Left_range() : p->Right_range()) +
           " +: " + std::to_string(w.c) + "]";
  }

  std::string sizeCast(const Lin& w, const std::string& e) {
    std::string ws = w.str();
    if (w.isConst()) return ws + "'(" + e + ")";
    return "(" + ws + ")'(" + e + ")";
  }

  // An expression as an operand of an integer operation: a ranged integer
  // held as a vector is converted to int first.
  std::string intOperand(const any* x) {
    Ty t = tyOf(x);
    std::string s = ex(x);
    if (t.rangedInt) return "int'(" + s + ")";
    return s;
  }

  bool exactCompare(const Ty& a, const Ty& b) {
    // std_logic / std_logic_vector / records holding them: enumeration
    // equality, 'X' = 'X'.
    auto logicLike = [](const Ty& t) {
      return t.k == Ty::Bit || (t.k == Ty::Vec && !t.numeric) ||
             t.k == Ty::Rec || t.k == Ty::Arr;
    };
    return logicLike(a) && logicLike(b);
  }

  // An operand of a logical operation: a bit with a vector (VHDL-2008) is
  // applied to each element, replicated.
  std::string bitOperand(const operation* o, const any* x, const Ty& t,
                         const Ty& other) {
    if (t.k == Ty::Bit && other.k == Ty::Vec) {
      if (!other.hasWidth)
        refuse(o,
               "logical operation of a bit and an "
               "unsized vector");
      return "{" + other.w.str() + "{" + ex(x) + "}}";
    }
    return ex(x);
  }

  std::string binary(const operation* o, std::string_view svOp) {
    std::vector<const any*> ops = operands(o);
    return "(" + intOperand(ops.at(0)) + " " + std::string(svOp) + " " +
           intOperand(ops.at(1)) + ")";
  }

  // A numeric comparison compares the values: of an unsigned vector and a
  // signed value (a signed vector, an integer), the unsigned one is
  // extended by a zero bit and compared signed (SystemVerilog would compare
  // both unsigned).
  // Under std_logic_arith, a comparison of a vector with an integer
  // truncates the integer to the vector's length (+ 1 when unsigned): one
  // of a constant that fits is exact, any other is refused.
  void arithCompare(const operation* o, const Ty& vt, const any* i) {
    const bool sign = vt.numeric ? vt.sign : m_arith == Arith::Signed;
    int64_t n;
    if (vt.hasWidth && vt.w.isConst() && vt.w.c > 0 && vt.w.c < 62 &&
        constEval(i, n)) {
      const int64_t bits = sign ? vt.w.c : vt.w.c + 1;
      const int64_t lim = int64_t{1} << (bits - 1);
      if (n >= -lim && n < lim) return;
    }
    refuse(o,
           "comparison of a vector with an integer under ieee.std_logic_arith "
           "(the integer is truncated to the length of the vector)");
  }

  std::string compare(const operation* o, std::string_view svOp) {
    std::vector<const any*> ops = operands(o);
    Ty a = tyOf(ops.at(0)), b = tyOf(ops.at(1));
    if (m_arith != Arith::None) {
      if (a.k == Ty::Vec && b.k == Ty::Int) arithCompare(o, a, ops.at(1));
      if (b.k == Ty::Vec && a.k == Ty::Int) arithCompare(o, b, ops.at(0));
    }
    auto isSigned = [](const Ty& t) {
      return (t.k == Ty::Vec && t.numeric && t.sign) || t.k == Ty::Int;
    };
    auto isUnsigned = [](const Ty& t) {
      return t.k == Ty::Vec && t.numeric && !t.sign;
    };
    auto side = [&](const any* x, const Ty& t, const Ty& other) {
      if (isUnsigned(t) && isSigned(other))
        return "$signed({1'b0, " + ex(x) + "})";
      // A literal takes the type of the other operand: signed with a
      // signed one (an SV bit string is unsigned, and would make the
      // comparison unsigned).
      if (x->UhdmType() == uhdmconstant && t.k == Ty::Vec && !t.numeric &&
          other.k == Ty::Vec && other.numeric && other.sign)
        return "$signed(" + ex(x) + ")";
      return intOperand(x);
    };
    return "(" + side(ops.at(0), a, b) + " " + std::string(svOp) + " " +
           side(ops.at(1), b, a) + ")";
  }

  // a op b in 64 bits; false when the result does not fit (portable
  // checks: no __int128, no compiler builtins).
  static bool add64(int64_t a, int64_t b, int64_t& r) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b))
      return false;
    r = a + b;
    return true;
  }
  static bool sub64(int64_t a, int64_t b, int64_t& r) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b))
      return false;
    r = a - b;
    return true;
  }
  static bool mul64(int64_t a, int64_t b, int64_t& r) {
    if (a == 0 || b == 0) {
      r = 0;
      return true;
    }
    if ((a == -1 && b == INT64_MIN) || (b == -1 && a == INT64_MIN))
      return false;
    if (a > 0 ? (b > 0 ? a > INT64_MAX / b : b < INT64_MIN / a)
              : (b > 0 ? a < INT64_MIN / b : a < INT64_MAX / b))
      return false;
    r = a * b;
    return true;
  }

  // The value of a static integer expression of literals; false when it has
  // another operand, or (with *overflow set) when it leaves 64 bits.
  bool constEval(const any* x, int64_t& v, bool* overflow = nullptr) {
    if (const constant* c = any_cast<const constant*>(x)) {
      int64_t i;
      if (!intValue(c, i)) return false;
      v = i;
      return true;
    }
    const operation* o = any_cast<const operation*>(x);
    if (o == nullptr) return false;
    auto ovf = [&]() {
      if (overflow) *overflow = true;
      return false;
    };
    std::vector<const any*> ops = operands(o);
    int64_t a = 0, b = 0;
    if (ops.empty() || !constEval(ops[0], a, overflow)) return false;
    if (ops.size() == 1) {
      if (o->VpiOpType() == vpiMinusOp) {
        if (a == INT64_MIN) return ovf();
        v = -a;
      } else if (o->VpiOpType() == vpiPlusOp) {
        v = a;
      } else {
        return false;
      }
      return true;
    }
    if (ops.size() != 2 || !constEval(ops[1], b, overflow)) return false;
    switch (o->VpiOpType()) {
      case vpiAddOp:
        if (!add64(a, b, v)) return ovf();
        return true;
      case vpiSubOp:
        if (!sub64(a, b, v)) return ovf();
        return true;
      case vpiMultOp:
        if (!mul64(a, b, v)) return ovf();
        return true;
      case vpiDivOp:
        if (b == 0) return false;
        if (a == INT64_MIN && b == -1) return ovf();
        v = a / b;
        return true;
      case vpiPowerOp: {
        if (b < 0) return false;
        v = 1;
        for (int64_t k = 0; k < b; k++) {
          if (!mul64(v, a, v)) return ovf();
          if (v == 0 || v == 1) break;
        }
        return true;
      }
      default:
        return false;
    }
  }

  std::string exOp(const operation* o, const Ty* want) {
    std::vector<const any*> ops = operands(o);
    const int op = o->VpiOpType();
    // A static integer value an int cannot hold: VHDL-2019's integer has 64
    // bits.
    if (op == vpiAddOp || op == vpiSubOp || op == vpiMultOp || op == vpiDivOp ||
        op == vpiPowerOp || op == vpiMinusOp) {
      int64_t v = 0;
      bool overflow = false;
      const bool known = constEval(o, v, &overflow);
      if (overflow || (known && (v < INT32_MIN || v > INT32_MAX)))
        refuse(o,
               "integer value beyond 32 bits (integer is translated to "
               "int)");
    }
    // Of characters: of their positions.
    if ((op == vpiEqOp || op == vpiNeqOp || op == vpiLtOp || op == vpiLeOp ||
         op == vpiGtOp || op == vpiGeOp) &&
        ops.size() == 2 &&
        (tyOrUnknown(ops[0]).k == Ty::Char ||
         tyOrUnknown(ops[1]).k == Ty::Char)) {
      Ty c;
      c.k = Ty::Char;
      static const std::map<int, const char*> kRel = {
          {vpiEqOp, " == "}, {vpiNeqOp, " != "}, {vpiLtOp, " < "},
          {vpiLeOp, " <= "}, {vpiGtOp, " > "},   {vpiGeOp, " >= "}};
      return "(" + ex(ops[0], &c) + kRel.at(op) + ex(ops[1], &c) + ")";
    }
    switch (op) {
      case vpiEqOp:
      case vpiNeqOp: {
        // Of access values: of the handles (null the null handle).
        if (tyOrUnknown(ops.at(0)).k == Ty::Ptr ||
            tyOrUnknown(ops.at(1)).k == Ty::Ptr) {
          Ty pt;
          pt.k = Ty::Ptr;
          return "(" + ex(ops.at(0), &pt) + (op == vpiEqOp ? " == " : " != ") +
                 ex(ops.at(1), &pt) + ")";
        }
        // Of strings (a line's): of their characters (of two lengths,
        // unequal, as in VHDL).
        if ((strValue(ops.at(0)) && strValue(ops.at(1))) ||
            tyOrUnknown(ops.at(0)).k == Ty::Str ||
            tyOrUnknown(ops.at(1)).k == Ty::Str)
          return "(" + strExpr(ops.at(0)) + (op == vpiEqOp ? " == " : " != ") +
                 strExpr(ops.at(1)) + ")";
        Ty a = tyOf(ops.at(0)), b = tyOf(ops.at(1));
        if (a.k == Ty::Vec && b.k == Ty::Vec && !a.numeric && !b.numeric &&
            a.hasWidth && b.hasWidth && !(a.w == b.w)) {
          Lin d = a.w - b.w;
          if (d.isConst())
            return op == vpiEqOp ? "1'b0" : "1'b1";  // lengths differ
          refuse(o, "array equality of vectors whose lengths may differ");
        }
        const bool exact = exactCompare(a, b);
        if (exact) return binary(o, op == vpiEqOp ? "===" : "!==");
        return compare(o, op == vpiEqOp ? "==" : "!=");
      }
      case vpiLtOp:
      case vpiLeOp:
      case vpiGtOp:
      case vpiGeOp: {
        Ty a = tyOf(ops.at(0)), b = tyOf(ops.at(1));
        if ((a.k == Ty::Vec && !a.numeric) || (b.k == Ty::Vec && !b.numeric)) {
          if (!(a.hasWidth && b.hasWidth && a.w == b.w))
            refuse(o, "ordering of arrays of different lengths");
        }
        // Of enumeration values: of their positions (the SystemVerilog
        // encoding, from 0 in the order of the literals).
        if ((a.k == Ty::Enum && b.k == Ty::Enum) && sameTs(a.ts, b.ts)) {
          const char* e = op == vpiLtOp   ? " < "
                          : op == vpiLeOp ? " <= "
                          : op == vpiGtOp ? " > "
                                          : " >= ";
          return "(int'(" + ex(ops.at(0), &a) + ")" + e + "int'(" +
                 ex(ops.at(1), &b) + "))";
        }
        if (a.k == Ty::Enum || b.k == Ty::Enum)
          refuse(o, "ordering of enumeration values of unknown types");
        // Lexicographic in VHDL; SystemVerilog has no ordering of unpacked
        // arrays or of structures.
        if (a.k == Ty::Arr || b.k == Ty::Arr || a.k == Ty::Rec ||
            b.k == Ty::Rec || a.k == Ty::Unknown || b.k == Ty::Unknown)
          refuse(o, "ordering of arrays that are not vectors");
        const char* s = op == vpiLtOp   ? "<"
                        : op == vpiLeOp ? "<="
                        : op == vpiGtOp ? ">"
                                        : ">=";
        return compare(o, s);
      }
      case vpiLogAndOp:
        return "(" + ex(ops.at(0)) + " && " + ex(ops.at(1)) + ")";
      case vpiLogOrOp:
        return "(" + ex(ops.at(0)) + " || " + ex(ops.at(1)) + ")";
      case vpiNotOp:
        return "(!" + ex(ops.at(0)) + ")";
      case vpiAddOp:
      case vpiSubOp:
      case vpiMultOp:
      case vpiDivOp:
      case vpiModOp:
      case vpiVhdlModOp: {
        Ty t = tyOfOp(o);
        const char* s = op == vpiAddOp    ? "+"
                        : op == vpiSubOp  ? "-"
                        : op == vpiMultOp ? "*"
                        : op == vpiDivOp  ? "/"
                                          : "%";
        // Of times (femtoseconds, in 64 bits) and of reals: SystemVerilog's
        // operator (a time / an integer truncates, as VHDL's).
        // A time by a real: in double, rounded to the femtosecond, a half
        // away from 0 (nvc's; SystemVerilog's conversion, 6.24.1).
        if (t.k == Ty::Time &&
            (tyOf(ops.at(0)).k == Ty::Real || tyOf(ops.at(1)).k == Ty::Real)) {
          auto side = [&](const any* y) {
            return tyOf(y).k == Ty::Time ? "real'(" + ex(y) + ")" : ex(y);
          };
          return "longint'(" + side(ops.at(0)) + " " + s + " " +
                 side(ops.at(1)) + ")";
        }
        // mod of times: of the sign of the right operand; rem (%), of the
        // left, as SystemVerilog's.
        if (t.k == Ty::Time && op == vpiVhdlModOp) {
          const std::string a = ex(ops.at(0)), b = ex(ops.at(1));
          return "(((" + a + " % " + b + ") + " + b + ") % " + b + ")";
        }
        // A real by a universal integer (T'POS(x) * 2.0): the integer a
        // real (Verilator does not convert a cast of it).
        if (t.k == Ty::Real &&
            (tyOf(ops.at(0)).k == Ty::Int || tyOf(ops.at(1)).k == Ty::Int)) {
          auto side = [&](const any* y) {
            return tyOf(y).k == Ty::Int ? "real'(" + intOperand(y) + ")"
                                        : ex(y);
          };
          return "(" + side(ops.at(0)) + " " + s + " " + side(ops.at(1)) + ")";
        }
        if (t.k == Ty::Time || t.k == Ty::Real) return binary(o, s);
        // A time / a time: the 64-bit quotient, an integer (an int where
        // it is assigned).
        if (t.k == Ty::Int && tyOf(ops.at(0)).k == Ty::Time)
          return binary(o, s);
        if (t.k == Ty::Int) {
          if (op == vpiVhdlModOp) {
            std::string a = intOperand(ops.at(0)), b = intOperand(ops.at(1));
            return "(((" + a + " % " + b + ") + " + b + ") % " + b + ")";
          }
          return binary(o, s);
        }
        if (op == vpiVhdlModOp && t.sign) refuse(o, "mod of signed vectors");
        return sizeCast(t.w, binary(o, s).substr(0));
      }
      case vpiPowerOp: {
        Ty a = tyOf(ops.at(0)), b = tyOf(ops.at(1));
        if (a.k != Ty::Int || b.k != Ty::Int)
          refuse(o, "** on a value that is not an integer");
        return binary(o, "**");
      }
      case vpiMinusOp: {
        Ty t = tyOf(ops.at(0));
        if (t.k == Ty::Int) return "(-" + intOperand(ops.at(0)) + ")";
        if (t.k == Ty::Time || t.k == Ty::Real)
          return "(-" + ex(ops.at(0)) + ")";
        if (t.k == Ty::Vec && t.numeric && t.sign && t.hasWidth)
          return sizeCast(t.w, "-" + ex(ops.at(0)));
        refuse(o, "negation of a value that is not signed");
      }
      case vpiPlusOp:
        return ex(ops.at(0));
      case vpiAbsOp: {
        Ty t = tyOf(ops.at(0));
        if (t.k != Ty::Int && t.k != Ty::Time && t.k != Ty::Real)
          refuse(o, "abs of a value that is not a number");
        const std::string a = intOperand(ops.at(0));
        return "((" + a + " < 0) ? -" + a + " : " + a + ")";
      }
      case vpiUnaryAndOp:
      case vpiUnaryNandOp:
      case vpiUnaryOrOp:
      case vpiUnaryNorOp:
      case vpiUnaryXorOp:
      case vpiUnaryXNorOp: {
        Ty t = tyOf(ops.at(0));
        if (t.k != Ty::Vec)
          refuse(o, "reduction of a value that is not a vector");
        const char* s = op == vpiUnaryAndOp    ? "&"
                        : op == vpiUnaryNandOp ? "~&"
                        : op == vpiUnaryOrOp   ? "|"
                        : op == vpiUnaryNorOp  ? "~|"
                        : op == vpiUnaryXorOp  ? "^"
                                               : "~^";
        return "(" + std::string(s) + ex(ops.at(0)) + ")";
      }
      case vpiBitNegOp: {
        Ty t = tyOf(ops.at(0));
        if (t.k == Ty::Vec) {
          if (!t.hasWidth) refuse(o, "not of an unsized vector");
          return sizeCast(t.w, "~" + ex(ops.at(0)));
        }
        if (t.k == Ty::Bool) return "(!" + ex(ops.at(0)) + ")";
        return "(~" + ex(ops.at(0)) + ")";
      }
      case vpiBitAndOp:
      case vpiBitOrOp:
      case vpiBitXorOp: {
        Ty a = tyOf(ops.at(0)), b = tyOf(ops.at(1));
        if (a.k == Ty::Vec && b.k == Ty::Vec &&
            !(a.hasWidth && b.hasWidth && a.w == b.w))
          refuse(o, "logical operation on vectors of different lengths");
        if (a.k == Ty::Bool) {
          const char* s = op == vpiBitAndOp  ? "&&"
                          : op == vpiBitOrOp ? "||"
                                             : "!=";
          return "(" + ex(ops.at(0)) + " " + s + " " + ex(ops.at(1)) + ")";
        }
        const char* s = op == vpiBitAndOp ? "&" : op == vpiBitOrOp ? "|" : "^";
        return "(" + bitOperand(o, ops.at(0), a, b) + " " + s + " " +
               bitOperand(o, ops.at(1), b, a) + ")";
      }
      case vpiBitXnorOp:
      case vpiBitNandOp:
      case vpiBitNorOp: {
        Ty a = tyOf(ops.at(0)), b = tyOf(ops.at(1));
        if (a.k == Ty::Vec && b.k == Ty::Vec &&
            !(a.hasWidth && b.hasWidth && a.w == b.w))
          refuse(o, "logical operation on vectors of different lengths");
        const char* s = op == vpiBitXnorOp   ? "^"
                        : op == vpiBitNandOp ? "&"
                                             : "|";
        std::string e = "~(" + bitOperand(o, ops.at(0), a, b) + " " + s + " " +
                        bitOperand(o, ops.at(1), b, a) + ")";
        if (a.k == Ty::Bool) refuse(o, "nand / nor / xnor on booleans");
        if (a.k == Ty::Vec) return sizeCast(a.w, e);
        if (b.k == Ty::Vec) return sizeCast(b.w, e);
        return "1'(" + e + ")";
      }
      case vpiLShiftOp:
      case vpiRShiftOp:
      case vpiArithLShiftOp:
      case vpiArithRShiftOp: {
        Ty t = tyOf(ops.at(0));
        if (t.k != Ty::Vec || !t.hasWidth)
          refuse(o, "shift of an unsized value");
        const char* s = (op == vpiLShiftOp || op == vpiArithLShiftOp) ? "<<"
                        : op == vpiRShiftOp                           ? ">>"
                                                                      : ">>>";
        return sizeCast(t.w,
                        ex(ops.at(0)) + " " + s + " " + intOperand(ops.at(1)));
      }
      case vpiConcatOp: {
        std::string s = "{";
        for (size_t i = 0; i < ops.size(); i++) {
          if (i) s += ", ";
          s += ex(ops[i]);
        }
        tyOfOp(o);  // refuses what is not a bit or sized vector
        return s + "}";
      }
      case vpiConditionOp:
        return "(" + ex(ops.at(0)) + " ? " + ex(ops.at(1), want) + " : " +
               ex(ops.at(2), want) + ")";
      case vpiCastOp: {
        const typespec* to = actualTs(o->Typespec());
        Ty tt = tyOfTs(to, o);
        Ty inner = tyOf(ops.at(0));
        if (any_cast<const operation*>(ops.at(0)) &&
            any_cast<const operation*>(ops.at(0))->VpiOpType() ==
                vpiAssignmentPatternOp)
          return ex(ops.at(0), &tt);
        if (tt.k == Ty::Vec && inner.k == Ty::Vec) {
          if (tt.hasWidth && inner.hasWidth && !(tt.w == inner.w))
            refuse(o, "conversion between vectors of different lengths");
          if (tt.numeric && tt.sign) return "$signed(" + ex(ops.at(0)) + ")";
          return "$unsigned(" + ex(ops.at(0)) + ")";
        }
        if (tt.k == Ty::Int && inner.k == Ty::Int) return intOperand(ops.at(0));
        // REAL(i), exact; INTEGER(r), to the nearest, a half away from 0
        // (LRM 9.3.6), as SystemVerilog's cast (6.24.1).
        if (tt.k == Ty::Real && inner.k == Ty::Int)
          return "real'(" + intOperand(ops.at(0)) + ")";
        if (tt.k == Ty::Int && inner.k == Ty::Real)
          return "int'(" + ex(ops.at(0)) + ")";
        // An integer as a numeric vector of a known length: its low bits,
        // as std_logic_arith's comparison with an integer reads it
        // (CONV_SIGNED(R, L'length + 1), the builder's conversion).
        if (tt.k == Ty::Vec && tt.numeric && tt.hasWidth && inner.k == Ty::Int)
          return (tt.sign ? "$signed(" : "$unsigned(") +
                 sizeCast(tt.w, intOperand(ops.at(0))) + ")";
        if (tt.k == Ty::Rec && inner.k == Ty::Rec && tt.ts != inner.ts)
          return recordConversion(o, tt, inner, ops.at(0));
        if (tt.k == inner.k && tt.k != Ty::Unknown) return ex(ops.at(0), &tt);
        refuse(o, "type conversion");
      }
      case vpiAssignmentPatternOp:
        return aggregate(o, want);
      default:
        break;
    }
    refuse(o, "operation " + std::to_string(op));
  }

  // An aggregate, given the type of its target.
  // A conversion between record types maps the elements by name (LRM
  // 9.3.6), where a SystemVerilog assignment between structures maps them
  // by position: an assignment pattern of each target member.
  std::string recordConversion(const operation* o, const Ty& to, const Ty& from,
                               const any* x) {
    const struct_typespec* ts = any_cast<const struct_typespec*>(to.ts);
    const struct_typespec* fs = any_cast<const struct_typespec*>(from.ts);
    if (ts == nullptr || fs == nullptr || ts->Members() == nullptr ||
        fs->Members() == nullptr || x->UhdmType() != uhdmref_obj)
      refuse(o, "conversion of a record that is not a signal or a variable");
    const std::string base = ex(x);
    std::string s = "'{";
    std::string sep;
    for (const typespec_member* m : *ts->Members()) {
      const typespec_member* fm = nullptr;
      for (const typespec_member* c : *fs->Members())
        if (lower(c->VpiName()) == lower(m->VpiName())) fm = c;
      if (fm == nullptr) refuse(o, "record conversion without a member");
      Ty mt = tyOfTs(actualTs(m->Typespec()), m);
      Ty ft = tyOfTs(actualTs(fm->Typespec()), fm);
      std::string v = base;
      v += ".";
      v += declName(fm);
      if (mt.k != ft.k || (mt.k == Ty::Vec && !(mt.w == ft.w)) ||
          mt.k == Ty::Rec || mt.k == Ty::Arr)
        refuse(o, "record conversion of the member " +
                      std::string(m->VpiName()) + " of another type");
      if (mt.k == Ty::Int && ft.rangedInt)
        v = std::string("int'(").append(v).append(")");
      if (mt.k == Ty::Int && mt.rangedInt) v = sizeCast(mt.w, v);
      s.append(sep).append(declName(m)).append(": ").append(v);
      sep = ", ";
    }
    return s + "}";
  }

  // A named aggregate: of a record, the value of each member in order; of a
  // vector of constant bounds, the concatenation of its elements, left to
  // right.  Choices are expanded by the builder (one per index).
  std::string namedAggregate(const operation* o, const Ty& t,
                             const std::vector<const any*>& ops) {
    const any* others = nullptr;
    std::map<std::string, const any*> byName;
    for (const any* a : ops) {
      const tagged_pattern* tp = any_cast<const tagged_pattern*>(a);
      if (tp == nullptr) refuse(o, "aggregate mixing positional and named");
      const ref_typespec* rt = tp->Typespec();
      const typespec* cts = rt ? rt->Actual_typespec() : nullptr;
      if (cts && cts->VpiName() == "default" &&
          (tp->Choices() == nullptr || tp->Choices()->empty())) {
        others = tp->Pattern();
        continue;
      }
      if (tp->Choices() && !tp->Choices()->empty())
        refuse(o, "aggregate choice that is not static");
      std::string k = lower(tp->VpiName());
      if (k.empty() || byName.count(k))
        refuse(o, "aggregate choice that is not static");
      byName[k] = tp->Pattern();
    }
    if (t.k == Ty::Rec) {
      const struct_typespec* st = any_cast<const struct_typespec*>(t.ts);
      if (st == nullptr || st->Members() == nullptr)
        refuse(o, "aggregate whose type is not known");
      std::string s = "'{";
      std::string sep;
      size_t used = 0;
      for (const typespec_member* m : *st->Members()) {
        auto it = byName.find(lower(m->VpiName()));
        const any* v = it != byName.end() ? it->second : others;
        if (it != byName.end()) used++;
        if (v == nullptr)
          refuse(o, "aggregate without member " + std::string(m->VpiName()));
        Ty mt = tyOfTs(actualTs(m->Typespec()), m);
        s += sep + declName(m) + ": " + ex(v, &mt);
        sep = ", ";
      }
      if (used != byName.size()) refuse(o, "aggregate choice of no member");
      return s + "}";
    }
    if (t.k == Ty::Vec) {
      const logic_typespec* lt = any_cast<const logic_typespec*>(t.ts);
      if (lt == nullptr || lt->Ranges() == nullptr || lt->Ranges()->size() != 1)
        refuse(o, "named aggregate of a vector whose bounds are not known");
      const range* r = lt->Ranges()->front();
      Lin L = lin(r->Left_expr()), R = lin(r->Right_expr());
      if (!L.isConst() || !R.isConst())
        refuse(o, "named aggregate of a vector whose bounds are not static");
      Ty bit;
      bit.k = Ty::Bit;
      std::string s = "{";
      std::string sep;
      size_t used = 0;
      const int64_t step = L.c <= R.c ? 1 : -1;
      for (int64_t i = L.c;; i += step) {
        auto it = byName.find(std::to_string(i));
        const any* v = it != byName.end() ? it->second : others;
        if (it != byName.end()) used++;
        if (v == nullptr)
          refuse(o, "aggregate without index " + std::to_string(i));
        if (tyOf(v).k != Ty::Bit)
          refuse(o, "named aggregate of elements that are not bits");
        s += sep + ex(v, &bit);
        sep = ", ";
        if (i == R.c) break;
      }
      if (used != byName.size()) refuse(o, "aggregate choice out of range");
      return s + "}";
    }
    refuse(o, "named aggregate of an array");
  }

  std::string aggregate(const operation* o, const Ty* want) {
    Ty t;
    if (const typespec* ts = actualTs(o->Typespec())) t = tyOfTs(ts, o);
    if (t.k == Ty::Unknown && want) t = *want;
    std::vector<const any*> ops = operands(o);
    if (ops.size() == 1)
      if (const tagged_pattern* tp = any_cast<const tagged_pattern*>(ops[0])) {
        const ref_typespec* rt = tp->Typespec();
        const bool others =
            rt && rt->Actual_typespec() &&
            rt->Actual_typespec()->VpiName() == "default" &&
            (tp->Choices() == nullptr || tp->Choices()->empty());
        if (!others) refuse(o, "named aggregate");
        Ty e = tyOf(tp->Pattern());
        if (t.k == Ty::Vec) {
          std::string v = ex(tp->Pattern());
          if (v == "1'b0") return "'0";
          if (v == "1'b1") return "'1";
          if (v == "1'bx") return "'x";
          if (v == "1'bz") return "'z";
          if (!t.hasWidth) refuse(o, "aggregate of an unsized vector");
          return "{" + t.w.str() + "{" + v + "}}";
        }
        if (t.k == Ty::Rec || t.k == Ty::Arr)
          return "'{default: " + ex(tp->Pattern()) + "}";
        (void)e;
        refuse(o, "aggregate whose type is not known");
      }
    bool named = false;
    for (const any* a : ops)
      if (any_cast<const tagged_pattern*>(a)) named = true;
    if (named) return namedAggregate(o, t, ops);
    // A positional aggregate of elements: as many as its type has.
    {
      int64_t len = -1;
      bool elems = true;
      if (t.k == Ty::Vec && t.hasWidth && t.w.isConst()) {
        len = t.w.c;
        for (const any* a : ops) elems = elems && tyOrUnknown(a).k == Ty::Bit;
      } else if (const array_typespec* at =
                     any_cast<const array_typespec*>(t.ts);
                 t.k == Ty::Arr && at && at->Ranges() &&
                 at->Ranges()->size() == 1) {
        Lin w = linOfRange(at->Ranges()->front());
        if (w.isConst()) len = w.c;
        for (const any* a : ops)
          elems = elems && tyOrUnknown(a).k != Ty::Arr &&
                  tyOrUnknown(a).k != Ty::Unknown;
      }
      if (len >= 0 && elems && static_cast<int64_t>(ops.size()) != len)
        refuse(o, "aggregate of " + std::to_string(ops.size()) +
                      " elements for a type of " + std::to_string(len));
    }
    if (t.k == Ty::Vec) {
      std::string s = "{";
      for (size_t i = 0; i < ops.size(); i++) {
        if (i) s += ", ";
        s += ex(ops[i]);
      }
      return s + "}";
    }
    if (t.k == Ty::Rec || t.k == Ty::Arr) {
      std::string s = "'{";
      for (size_t i = 0; i < ops.size(); i++) {
        if (i) s += ", ";
        s += ex(ops[i]);
      }
      return s + "}";
    }
    refuse(o, "aggregate whose type is not known");
  }

  std::string exCall(const func_call* f) {
    if (!supportFunction(f).empty()) return supportEx(f);
    const std::string fn = ieeeFunction(f);
    std::vector<const any*> args;
    if (f->Tf_call_args())
      for (const any* a : *f->Tf_call_args()) args.push_back(a);
    if (fn == "numeric_std.to_unsigned" || fn == "numeric_std.to_signed") {
      Ty a = tyOf(args.at(0));
      if (a.k != Ty::Int) refuse(f, "to_unsigned of a value not an integer");
      std::string s = sizeCast(lin(args.at(1)), intOperand(args.at(0)));
      return fn == "numeric_std.to_signed" ? "$signed(" + s + ")"
                                           : "$unsigned(" + s + ")";
    }
    if (fn == "numeric_std.resize") {
      Ty a = tyOf(args.at(0));
      if (a.k != Ty::Vec || !a.numeric || !a.hasWidth)
        refuse(f, "resize of a value that is not a sized unsigned / signed");
      Lin n = lin(args.at(1));
      Lin d = n - a.w;
      if (!a.sign) return "$unsigned(" + sizeCast(n, ex(args.at(0))) + ")";
      // A signed value made shorter keeps its sign bit (numeric_std).
      if (!d.isConst() || d.c < 0)
        refuse(f,
               "resize of a signed value to a width not known to be "
               "at least its own");
      return "$signed(" + sizeCast(n, ex(args.at(0))) + ")";
    }
    if (fn == "numeric_std.to_integer") {
      Ty a = tyOf(args.at(0));
      if (a.k != Ty::Vec || !a.numeric)
        refuse(f, "to_integer of a value that is not unsigned / signed");
      return "int'(" + ex(args.at(0)) + ")";
    }
    if (fn == "numeric_std.shift_left" || fn == "numeric_std.shift_right") {
      Ty a = tyOf(args.at(0));
      if (a.k != Ty::Vec || !a.numeric || !a.hasWidth)
        refuse(f, "shift of a value that is not a sized unsigned / signed");
      const char* s = fn == "numeric_std.shift_left" ? "<<"
                      : a.sign                       ? ">>>"
                                                     : ">>";
      std::string e = sizeCast(
          a.w, ex(args.at(0)) + " " + s + " " + intOperand(args.at(1)));
      return a.sign ? "$signed(" + e + ")" : e;
    }
    // maximum / minimum of two integers: an int.
    if (!minMaxName(f).empty() && minMax(f).empty())
      refuse(f, "call of " + std::string(f->VpiName()) +
                    " of values that are not two integers");
    if (const std::string mm = minMax(f); !mm.empty()) {
      const Lin la = lin(args[0]), lb = lin(args[1]);
      if (la.isConst() && lb.isConst())
        return std::to_string((la.c >= lb.c) == (mm == "maximum") ? la.c
                                                                  : lb.c);
      const std::string a = intOperand(args[0]), b = intOperand(args[1]);
      return "((" + a + (mm == "maximum" ? ") > (" : ") < (") + b + ") ? (" +
             a + ") : (" + b + "))";
    }
    if (f->Function() == nullptr && lower(f->VpiName()) == "endfile") {
      m_textio = true;
      return "vhd2sv_endfile(" + fileArg(oneArg(f)) + ")";
    }
    if (userSub(f->Function())) {
      const function* fn = f->Function();
      const std::string n = specialized(fn) ? specialize(fn, f) : qualName(fn);
      return n + "(" + callArgs(fn, f) + ")";
    }
    refuse(f, "call of " + std::string(f->VpiName()) +
                  " (only the clock edge and numeric_std conversions, resize "
                  "and shifts are translated yet)");
  }

  // The actuals of a call, in the order of the formals: an input as a value
  // of the formal's type, an output or inout as the variable it writes.
  std::string callArgs(const task_func* tf, const tf_call* c) {
    std::vector<const io_decl*> formals;
    if (tf->Io_decls())
      for (const io_decl* io : *tf->Io_decls()) formals.push_back(io);
    std::vector<const any*> args;
    if (c->Tf_call_args())
      for (const any* a : *c->Tf_call_args()) args.push_back(a);
    if (args.size() > formals.size())
      refuse(c, "call of more actuals than " + declName(tf) + " has formals");
    std::string r;
    for (size_t k = 0; k < args.size(); k++) {
      const io_decl* io = formals[k];
      if (!r.empty()) r += ", ";
      if (io->VpiDirection() != vpiInput) {
        r += lhsText(args[k]);
        continue;
      }
      Ty t = tyOfTs(objTs(io), io);
      std::string v = t.k == Ty::Int ? intOperand(args[k]) : ex(args[k], &t);
      r += v;
    }
    // Those it omits take their defaults (of the declaration).
    for (size_t k = args.size(); k < formals.size(); k++)
      if (formals[k]->Expr() == nullptr)
        refuse(c, "call that omits formal " + declName(formals[k]) +
                      ", of no default");
    return r;
  }

  // A slice of a signed vector is signed in VHDL, where a SystemVerilog
  // part-select is unsigned: $signed() of it, but as an assignment target
  // or a port connection.
  std::string signedSlice(const any* x, const typespec* ts,
                          const std::string& s) {
    const logic_typespec* lt = any_cast<const logic_typespec*>(ts);
    if (x == m_target || lt == nullptr) return s;
    const typespec* alias = actualTs(lt->Typedef_alias());
    if (alias && alias->UhdmType() == uhdmint_typespec) return s;
    if (lt->VpiSigned() ||
        named(ts, {"signed", "unresolved_signed", "u_signed"}))
      return "$signed(" + s + ")";
    return s;
  }

  // NOW, the current time (STD.STANDARD's function, of no declaration in the
  // model).
  static bool isNow(const any* x) {
    const ref_obj* r = any_cast<const ref_obj*>(x);
    return r && r->Actual_group() == nullptr && lower(r->VpiName()) == "now";
  }

  // The name of the object a reference designates.
  std::string refName(const ref_obj* r) {
    const any* a = r->Actual_group();
    if (isNow(r)) {
      // $time, in the unit of the module, 1 fs: exact.  A package has no
      // unit of its own to count it in.
      if (m_inPackage) refuse(r, "now in a package");
      m_timedUnit = true;
      return "longint'($time)";
    }
    if (a == nullptr)
      refuse(r, "reference to " + std::string(r->VpiName()) +
                    " that is not resolved");
    if (a->UhdmType() == uhdmenum_const) return qualName(a);
    if (a->UhdmType() == uhdmparameter) {
      // A constant of a package: by its package's name, unless an import
      // makes it visible.
      return qualName(a);
    }
    return declName(a);
  }

  // The name of a declaration of a VHDL package, pkg::name where the unit
  // being translated does not import it (an expanded name, work.pkg.t,
  // needs no use clause).
  std::string qualName(const any* decl) {
    const std::string n = declName(decl);
    const any* owner = decl->VpiParent();
    if (decl->UhdmType() == uhdmenum_const && owner) owner = owner->VpiParent();
    const package* p = any_cast<const package*>(owner);
    if (p == nullptr || !vhdlFile(p->VpiFile()) ||
        p->VpiFile().find("/pkg/ieee/") != std::string_view::npos)
      return n;
    const std::string pn = lower(unitName(p->VpiName()));
    // A subprogram of another package: by its package's name, as VHDL
    // resolves an overload of another scope by its signature (a local
    // function of the name would hide an imported one).
    const bool sub =
        decl->UhdmType() == uhdmfunction || decl->UhdmType() == uhdmtask;
    if (pn == m_unitPackage ||
        (!sub &&
         (m_imported.count(pn) || m_imported.count(pn + "::" + lower(n)))))
      return n;
    return declName(p) + "::" + n;
  }

  std::string ex(const any* x, const Ty* want = nullptr) {
    if (x == nullptr) refuse(x, "missing expression");
    // An access value where a value of another type is wanted, or the
    // reverse: VHDL the analyzer rejects (r := p for r := p.all).
    if (want && want->k != Ty::Unknown &&
        (want->k == Ty::Ptr || x->UhdmType() == uhdmref_obj ||
         x->UhdmType() == uhdmhier_path)) {
      const constant* k = any_cast<const constant*>(x);
      const Ty xt = tyOrUnknown(x);
      if ((k == nullptr || lower(k->VpiDecompile()) != "null") &&
          xt.k != Ty::Unknown && (xt.k == Ty::Ptr) != (want->k == Ty::Ptr))
        refuse(x,
               "value of an access type where one of another type is "
               "wanted, or the reverse");
    }
    switch (x->UhdmType()) {
      case uhdmconstant:
        return literal(any_cast<const constant*>(x), want);
      case uhdmref_obj: {
        // The variable of a loop over an enumeration range is an integer
        // in the model: as a value of the enumeration, its literal of that
        // position (the SystemVerilog enumeration counts from 0).
        if (want && want->k == Ty::Enum && want->ts &&
            any_cast<const enum_typespec*>(want->ts) && tyOf(x).k == Ty::Int)
          return svType(want->ts, x) + "'(" +
                 refName(any_cast<const ref_obj*>(x)) + ")";
        return refName(any_cast<const ref_obj*>(x));
      }
      case uhdmparameter:
        return declName(x);
      case uhdmbit_select: {
        const bit_select* b = any_cast<const bit_select*>(x);
        const any* a = b->Actual_group();
        if (a == nullptr) refuse(x, "index of an unresolved name");
        // Of a string: of the byte its index is from the left.
        if (tyOfTs(objTs(a), x).k == Ty::Str)
          return declName(a) + "[(" + intOperand(b->VpiIndex()) + ") - " +
                 std::to_string(strLeft(b, a)) + "]";
        return declName(a) + "[" + intOperand(b->VpiIndex()) + "]";
      }
      case uhdmpart_select: {
        const part_select* p = any_cast<const part_select*>(x);
        const any* a = p->Actual_group();
        if (a == nullptr) refuse(x, "slice of an unresolved name");
        if (tyOfTs(objTs(a), x).k == Ty::Str) {
          if (x == m_target)
            refuse(x, "assignment to a slice of a string (not translated yet)");
          return strSlice(p, a);
        }
        return signedSlice(x, objTs(a), declName(a) + slice(p, objTs(a)));
      }
      case uhdmhier_path: {
        const hier_path* h = any_cast<const hier_path*>(x);
        std::string s;
        if (h->Path_elems())
          for (const any* e : *h->Path_elems()) {
            if (!s.empty()) s += ".";
            const ref_obj* r = any_cast<const ref_obj*>(e);
            if (r == nullptr) refuse(x, "selected name");
            if (s.empty()) {
              if (e->UhdmType() != uhdmref_obj) {
                s += ex(e);  // an element of an array of records
                continue;
              }
              s += refName(r);
            } else {
              const any* a = r->Actual_group();
              s += a && a->UhdmType() == uhdmtypespec_member
                       ? declName(a)
                       : escaped(std::string(r->VpiName()));
            }
            // Through an access value: of the value it designates.
            {
              const any* ea = r->Actual_group();
              const typespec* ets = ea ? objTs(ea) : nullptr;
              if (ets == nullptr) ets = actualTs(r->Typespec());
              if (ptrTs(ets) && (e != h->Path_elems()->back() ||
                                 e->UhdmType() != uhdmref_obj))
                s = qualName(ets).append("::chk(").append(s).append(").v");
            }
            if (const bit_select* b = any_cast<const bit_select*>(e)) {
              s += "[" + intOperand(b->VpiIndex()) + "]";
            } else if (const part_select* ps =
                           any_cast<const part_select*>(e)) {
              const typespec* ets = nullptr;
              if (const any* ea = r->Actual_group()) ets = objTs(ea);
              if (ets == nullptr) ets = actualTs(r->Typespec());
              s += slice(ps, ets);
              if (e == h->Path_elems()->back()) s = signedSlice(x, ets, s);
            } else if (e->UhdmType() != uhdmref_obj) {
              refuse(e, "selected name element");
            }
          }
        return s;
      }
      case uhdmoperation: {
        // Of a LINE: l.all is the string itself, new string'(v) the value.
        const operation* o = any_cast<const operation*>(x);
        if (o->VpiOpType() == vpiVhdlDerefOp) {
          const std::vector<const any*> v = operands(o);
          if (v.size() == 1 && lineTs(objTs(target(v[0])))) return ex(v[0]);
          // (A dereference of null is an error, LRM 8.3: chk's $fatal.)
          if (v.size() == 1) {
            const Ty pt = tyOrUnknown(v[0]);
            if (pt.k == Ty::Ptr && ptrTs(pt.ts))
              return qualName(pt.ts) + "::chk(" + ex(v[0]) + ").v";
          }
          refuse(x, "dereference of an access value whose type is not known");
        }
        if (o->VpiOpType() == vpiVhdlNewOp) {
          const std::vector<const any*> v = operands(o);
          const typespec* ts = actualTs(o->Typespec());
          if (v.size() == 1 && ts &&
              (tyOfTs(ts, x).k == Ty::Str || named(ts, {"string"})))
            return strExpr(v[0]);
          // new T'(x): the class's make(x); new T: of T's initial value.
          if (ts) {
            const typespec* pt = ptrFor(ts, x, want);
            Ty et = tyOfTs(ts, x);
            if (v.size() == 1 && v[0]->UhdmType() != uhdmref_typespec)
              return qualName(pt) + "::make(" + ex(v[0], &et) + ")";
            // (Of SystemVerilog's initial value where it is T'left.)
            bool needed = false;
            const std::string l = leftValue(ts, x, needed);
            return qualName(pt) +
                   (needed && !l.empty() ? "::make(" + l + ")" : "::make0()");
          }
          refuse(x, "allocator of a value whose type is not known");
        }
        return exOp(o, want);
      }
      case uhdmfunc_call:
        return exCall(any_cast<const func_call*>(x));
      case uhdmattribute_name: {
        const attribute_name* an = any_cast<const attribute_name*>(x);
        const std::string n = lower(an->VpiName());
        if (an->Arguments() && an->Arguments()->size() == 1)
          if (std::string v; scalarAttr(an, v)) return v;
        if (an->Arguments() && !an->Arguments()->empty())
          refuse(x, "attribute with a parameter");
        const any* p = an->Prefix();
        if (p == nullptr || any_cast<const ref_typespec*>(p))
          refuse(x, "attribute of a type");
        if (std::string v; boundAttribute(an, v)) return v;
        if (lineTs(objTs(p)) || lineTs(objTs(target(p)))) {
          if (n == "length") return "int'(" + ex(p) + ".len())";
          refuse(x, "attribute '" + n + " of a line");
        }
        const std::string ps = ex(p);
        if (n == "length") return "$size(" + ps + ")";
        if (n == "high") return "$high(" + ps + ")";
        if (n == "low") return "$low(" + ps + ")";
        if (n == "left") return "$left(" + ps + ")";
        if (n == "right") return "$right(" + ps + ")";
        // (Of one element, either: a loop over it runs once.)
        if (n == "ascending") return "($left(" + ps + ") < $right(" + ps + "))";
        refuse(x, "attribute '" + n);
      }
      default:
        break;
    }
    refuse(x, "expression of class " + std::string(UhdmName(x->UhdmType())));
  }

  // The type an attribute's prefix names, or of the object it names.
  const typespec* attrPrefixTs(const attribute_name* an) {
    const any* p = an->Prefix();
    if (const ref_typespec* r = any_cast<const ref_typespec*>(p))
      return actualTs(r);
    return p ? objTs(target(p)) : nullptr;
  }

  // T'POS(x), T'VAL(n), T'SUCC(x), T'PRED(x), T'LEFTOF(x), T'RIGHTOF(x) of a
  // scalar type T: of an integer type, the value (T'VAL(n) n); of an
  // enumeration, a character or a boolean, the position of the value (the
  // SystemVerilog encoding counts from 0, as VHDL's positions), T'VAL a
  // cast of it.  An ascending type's LEFTOF is its PRED.  (The error of a
  // value out of T's range is not checked.)
  bool scalarAttr(const attribute_name* an, std::string& v) {
    const std::string n = lower(an->VpiName());
    if (n != "pos" && n != "val" && n != "succ" && n != "pred" &&
        n != "leftof" && n != "rightof")
      return false;
    const typespec* ts = attrPrefixTs(an);
    if (ts == nullptr) return false;
    const Ty t = tyOfTs(ts, an);
    const any* a = an->Arguments()->front();
    const bool integer = t.k == Ty::Int;
    if (!integer && t.k != Ty::Enum && t.k != Ty::Char && t.k != Ty::Bool &&
        !(t.k == Ty::Bit && bitType(ts)))
      return false;
    // The range of T: of an integer subtype, its range (of INTEGER, none
    // checked); of an enumeration, its positions.
    const range* rg = nullptr;
    if (const int_typespec* it = any_cast<const int_typespec*>(ts))
      if (it->Ranges() && !it->Ranges()->empty()) rg = it->Ranges()->front();
    if (const logic_typespec* lt = any_cast<const logic_typespec*>(ts))
      if (lt->Ranges() && !lt->Ranges()->empty()) rg = lt->Ranges()->front();
    const bool down = integer && rg && !rg->VhpiIsUpP();
    const enum_typespec* et = any_cast<const enum_typespec*>(ts);
    if (t.k == Ty::Enum && (et == nullptr || et->Enum_consts() == nullptr))
      return false;
    if (n == "pos") {
      // Of a literal: its position (of an enumeration SystemVerilog may
      // not declare, as SEVERITY_LEVEL).
      if (const ref_obj* r = any_cast<const ref_obj*>(a); r && et)
        if (const any* c = r->Actual_group();
            c && c->UhdmType() == uhdmenum_const)
          for (size_t k = 0; k < et->Enum_consts()->size(); k++)
            if (et->Enum_consts()->at(k) == c ||
                lower(et->Enum_consts()->at(k)->VpiName()) ==
                    lower(c->VpiName())) {
              v = std::to_string(k);
              return true;
            }
      // (Of a value the model folded to its position: that.)
      if (const constant* k = any_cast<const constant*>(a); k && !integer)
        if (int64_t p = 0;
            k->VpiConstType() != vpiStringConst &&
            k->VpiDecompile().find('\'') == std::string_view::npos &&
            intValue(k, p)) {
          v = std::to_string(p);
          return true;
        }
      v = integer ? "(" + intOperand(a) + ")" : "int'(" + ex(a, &t) + ")";
      return true;
    }
    std::string lo, hi;
    if (integer && rg) {
      lo = intOperand(down ? rg->Right_expr() : rg->Left_expr());
      hi = intOperand(down ? rg->Left_expr() : rg->Right_expr());
    } else if (t.k == Ty::Enum) {
      lo = "0";
      hi = std::to_string(et->Enum_consts()->size() - 1);
    } else if (!integer) {
      lo = "0";
      hi = t.k == Ty::Char ? "255" : "1";
    }
    auto checked = [&](const std::string& pos) {
      if (lo.empty()) return "(" + pos + ")";
      m_rangeFn = true;
      return "vhd2sv_in_range(" + pos + ", " + lo + ", " + hi + ")";
    };
    const std::string cast = integer           ? ""
                             : t.k == Ty::Char ? "8'"
                             : t.k == Ty::Bool || t.k == Ty::Bit
                                 ? "1'"
                                 : svType(ts, an) + "'";
    if (n == "val") {
      v = cast.empty() ? checked(intOperand(a))
                       : cast + "(" + checked(intOperand(a)) + ")";
      return true;
    }
    // (Of a descending type, LEFTOF is the next value up.)
    const bool up = n == "succ"   ? true
                    : n == "pred" ? false
                                  : (n == "rightof") != down;
    const std::string pos =
        integer ? "(" + intOperand(a) + ")" : "int'(" + ex(a, &t) + ")";
    v = cast.empty() ? checked(pos + (up ? " + 1" : " - 1"))
                     : cast + "(" + checked(pos + (up ? " + 1" : " - 1")) + ")";
    return true;
  }

  // An attribute of a formal of a specialization: of the bounds of the
  // type of its actual, a constant there (a type of the specialization
  // may name them, where the formal is not in scope).
  bool boundAttribute(const attribute_name* an, std::string& v) {
    const any* p = an->Prefix();
    if (p == nullptr || p->UhdmType() != uhdmref_obj) return false;
    auto it = m_formalTs.find(any_cast<const ref_obj*>(p)->Actual_group());
    if (it == m_formalTs.end()) return false;
    const VectorOfrange* rs = nullptr;
    if (const logic_typespec* lt = any_cast<const logic_typespec*>(it->second))
      rs = lt->Ranges();
    else if (const bit_typespec* bt = any_cast<const bit_typespec*>(it->second))
      rs = bt->Ranges();
    else if (const array_typespec* at =
                 any_cast<const array_typespec*>(it->second))
      rs = at->Ranges();
    if (rs == nullptr || rs->size() != 1) return false;
    const range* rg = rs->front();
    int64_t l = 0, rt = 0;
    if (!constInt(rg->Left_expr(), l) || !constInt(rg->Right_expr(), rt))
      return false;
    const std::string n = lower(an->VpiName());
    int64_t x;
    if (n == "left")
      x = l;
    else if (n == "right")
      x = rt;
    else if (n == "high")
      x = std::max(l, rt);
    else if (n == "low")
      x = std::min(l, rt);
    else if (n == "length")
      x = (l > rt ? l - rt : rt - l) + 1;
    else if (n == "ascending") {
      v = l < rt ? "1'b1" : "1'b0";
      return true;
    } else
      return false;
    v = std::to_string(x);
    return true;
  }

  // --------------------------------------------------------- type printing
  std::string rangeDim(const range* r) {
    // A null range (0 downto 1): SystemVerilog has no empty vector, and
    // [0:1] would be one of two bits.  Of generics: with their defaults.
    Lin n = linOfRange(r);
    int64_t len = n.c;
    bool known = true;
    for (const auto& [a, k] : n.t) {
      auto it = m_genericDefaults.find(a);
      if (it == m_genericDefaults.end()) {
        known = false;
        break;
      }
      len += k * it->second;
    }
    if (known && len <= 0)
      refuse(r, n.isConst() ? std::string("null range")
                            : "null range with the default values of its "
                              "generics");
    return "[" + ex(r->Left_expr()) + ":" + ex(r->Right_expr()) + "]";
  }

  // Where a type's unpacked dimensions start: they follow the name.
  static constexpr char kUnpacked = '\x01';

  // A declaration of `name` of type `ts`: "logic [7:0] x", "int x [0:3]".
  std::string decl(const typespec* ts, const any* at, const std::string& name) {
    std::string t = svType(ts, at);
    size_t u = t.find(kUnpacked);
    if (u == std::string::npos) return t + " " + name;
    return t.substr(0, u) + " " + name + " " + t.substr(u + 1);
  }

  // The SystemVerilog data type of an object of `ts`: "logic [7:0]".
  static bool vhdlFile(std::string_view f) {
    std::string l = lower(f);
    return l.size() > 4 &&
           (l.substr(l.size() - 4) == ".vhd" ||
            (l.size() > 5 && l.substr(l.size() - 5) == ".vhdl"));
  }

  std::string svType(const typespec* ts, const any* at) {
    if (ts == nullptr) refuse(at, "object whose type is not known");
    // A type a SystemVerilog package declares: by its name, pkg::t.
    if (!ts->VpiName().empty() && !ts->VpiFile().empty() &&
        !vhdlFile(ts->VpiFile()) &&
        ts->VpiFile().find("/pkg/ieee/") == std::string_view::npos &&
        (ts->UhdmType() == uhdmstruct_typespec ||
         ts->UhdmType() == uhdmenum_typespec ||
         ts->UhdmType() == uhdmunion_typespec ||
         ts->VpiName().find("::") != std::string_view::npos))
      return std::string(ts->VpiName());
    if (declaredType(ts) && ts->UhdmType() != uhdmlogic_typespec)
      return qualName(ts);
    if (declaredType(ts) && !actualTs(ts->Typedef_alias())) return qualName(ts);
    if (declaredType(ts)) {
      // A subtype: by its name, unless it is an integer one, whose objects
      // the model holds as vectors.
      const typespec* alias = actualTs(ts->Typedef_alias());
      if (alias->UhdmType() != uhdmint_typespec) return qualName(ts);
    }
    switch (ts->UhdmType()) {
      case uhdmlogic_typespec: {
        Ty t = tyOfTs(ts, at);
        const logic_typespec* lt = any_cast<const logic_typespec*>(ts);
        if (t.rangedInt) {
          std::string s = t.sign ? "logic signed " : "logic ";
          return s + rangeDim(lt->Ranges()->front());
        }
        if (t.k == Ty::Bit) return "logic";
        if (lt->Ranges() == nullptr || lt->Ranges()->empty())
          refuse(at, "object of an unconstrained array type");
        std::string s = t.sign ? "logic signed " : "logic ";
        for (const range* r : *lt->Ranges()) s += rangeDim(r);
        return s;
      }
      case uhdmbit_typespec: {
        const bit_typespec* bt = any_cast<const bit_typespec*>(ts);
        if (bt->Ranges() && !bt->Ranges()->empty()) {
          std::string s = "logic ";
          for (const range* r : *bt->Ranges()) s += rangeDim(r);
          return s;
        }
        // A bit_vector of no range (a port taking its length from the
        // actual) is no one-bit object.
        if (bt->VpiVector() || named(ts, {"bit_vector"}))
          refuse(at, "object of an unconstrained array type");
        return "logic";
      }
      case uhdmint_typespec:
      case uhdminteger_typespec: {
        // (A record member of a range-constrained integer too: the model
        // holds it as an integer.)
        return "int";
      }
      case uhdmarray_typespec: {
        const array_typespec* a = any_cast<const array_typespec*>(ts);
        const typespec* e = actualTs(a->Elem_typespec());
        if (a->Ranges() == nullptr || a->Ranges()->empty())
          refuse(at, "object of an unconstrained array type");
        std::string es = svType(e, at);
        std::string dims;
        for (const range* r : *a->Ranges()) dims += rangeDim(r);
        // Of an element that is not a packed type (int, string): an
        // unpacked array, its dimensions after the name (kUnpacked).
        if (size_t u = es.find(kUnpacked); u != std::string::npos)
          return es.substr(0, u) + kUnpacked + dims + es.substr(u + 1);
        if (es == "int" || es == "string" || es == "real" ||
            es == "byte unsigned" || unpackedRec(e) || ptrTs(e))
          return es + kUnpacked + dims;
        // Packed: the element dims follow the array's.
        size_t br = es.find('[');
        if (br == std::string::npos) return es + " " + dims;
        return es.substr(0, br) + dims + es.substr(br);
      }
      case uhdmstring_typespec:
        return "string";
      // TIME, in femtoseconds, the unit of every translation: a signed 64-bit
      // integer, as VHDL's (SystemVerilog's time is unsigned).
      case uhdmtime_typespec:
        return "longint";
      case uhdmreal_typespec:
        return "real";
      // CHARACTER: its position (ISO 8859-1), as a string's byte.
      case uhdmbyte_typespec:
        return "byte unsigned";
      case uhdmaccess_typespec:
        if (lineTs(ts)) return "string";
        if (declaredType(ts)) return qualName(ts);
        break;
      case uhdmfile_typespec:
        if (textTs(ts)) return "int";
        refuse(at, "file of a type other than string (not translated yet)");
      default:
        break;
    }
    refuse(at, "object of type " + std::string(ts->VpiName()));
  }

  // A record that a packed structure cannot hold: of a real element (or of
  // an array of them, or of a record of one).  It is an unpacked
  // structure, and an array of it an unpacked array.
  bool unpackedRec(const typespec* ts, int depth = 0) {
    const struct_typespec* st = any_cast<const struct_typespec*>(ts);
    if (st == nullptr || st->Members() == nullptr || depth > 16) return false;
    for (const typespec_member* m : *st->Members()) {
      const typespec* mt = actualTs(m->Typespec());
      for (int g = 0; g < 16; g++) {
        const array_typespec* a = any_cast<const array_typespec*>(mt);
        if (a == nullptr) break;
        mt = actualTs(a->Elem_typespec());
      }
      if (mt == nullptr) continue;
      if (mt->UhdmType() == uhdmreal_typespec ||
          mt->UhdmType() == uhdmstring_typespec || ptrTs(mt))
        return true;
      if (unpackedRec(mt, depth + 1)) return true;
    }
    return false;
  }

  // A parameter's type: int for an integer, bit for a boolean.
  std::string paramType(const typespec* ts, const any* at) {
    if (ts == nullptr) refuse(at, "generic whose type is not known");
    Ty t = tyOfTs(ts, at);
    if (t.k == Ty::Int) return "int";
    if (t.k == Ty::Bool) return "bit";
    if (t.k == Ty::Str) return "string";
    return svType(ts, at);
  }

  // ----------------------------------------------------------- statements
  struct ProcCtx {
    bool comb = false;   // signals assigned with `=`
    bool timed = false;  // a process of wait statements
    bool once = false;   // one that runs once (it ends with `wait;`)
    // Of a process that runs once: the assignments of each signal, and
    // those in a loop.
    const std::map<const any*, int>* assigns = nullptr;
    const std::set<const any*>* looped = nullptr;
  };

  // The signal assignments of a statement: their number by signal, and
  // those in a loop.
  void signalAssigns(const any* body, std::map<const any*, int>& assigns,
                     std::set<const any*>& looped) {
    contains(body, [&](const any* x) {
      if (const assignment* a = any_cast<const assignment*>(x)) {
        const any* t = target(a->Lhs());
        if (t && !isVariable(t)) assigns[t]++;
      }
      const any* loopBody = x->UhdmType() == uhdmfor_stmt
                                ? any_cast<const for_stmt*>(x)->VpiStmt()
                            : x->UhdmType() == uhdmwhile_stmt
                                ? any_cast<const while_stmt*>(x)->VpiStmt()
                            : x->UhdmType() == uhdmforever_stmt
                                ? any_cast<const forever_stmt*>(x)->VpiStmt()
                                : nullptr;
      if (loopBody)
        contains(loopBody, [&](const any* y) {
          if (y->UhdmType() == uhdmassignment) looped.insert(y);
          return false;
        });
      return false;
    });
  }

  // A signal assignment with a delay or a waveform:
  //   s <= v0 [after t0], v1 after t1, ...;
  // VHDL's inertial delay deletes a pending transaction of the driver that
  // a new assignment supersedes, where SystemVerilog's `s <= #(t) v`
  // keeps each.  They are the same when the driver gets one assignment
  // only: that of a process that runs once, which assigns the signal by
  // this statement alone, outside a loop.  Then every element matures, as
  // `s <= #(ti) vi`, whether the assignment is inertial or transport.
  void waveform(const assignment* a, int depth, std::string& out,
                const ProcCtx& pc) {
    const char* why = nullptr;
    const any* tgt = target(a->Lhs());
    if (!pc.timed)
      why = "in a process of a sensitivity list";
    else if (!pc.once)
      why = "in a process that runs again";
    else if (pc.looped->count(a))
      why = "in a loop";
    else if (tgt == nullptr || isVariable(tgt) || pc.assigns->count(tgt) == 0 ||
             pc.assigns->at(tgt) != 1)
      why = "to a signal the process assigns again";
    if (why)
      refuse(a, std::string("signal assignment with a delay ") + why +
                    " (an inertial delay may delete a transaction)");
    if (a->Delay_control() || a->Waveform_elems() == nullptr)
      refuse(a, "signal assignment with a delay that is not a waveform");
    Ty lt = tyOf(a->Lhs());
    for (const waveform_elem* w : *a->Waveform_elems()) {
      if (w->VhpiIsUnaffectedP() || w->Value() == nullptr)
        refuse(a, "waveform of a null transaction");
      std::string rhs = ex(w->Value(), &lt);
      if (lt.rangedInt && tyOf(w->Value()).k == Ty::Int &&
          !tyOf(w->Value()).rangedInt && lt.hasWidth)
        rhs = sizeCast(lt.w, rhs);
      std::string d;
      if (w->Time()) {
        int64_t fs = 0;
        d = delayOf(w->Time(), fs);
        if (fs == 0) d.clear();
      }
      ind(out, depth);
      out += lhsText(a->Lhs());
      out += " <= ";
      if (!d.empty()) {
        out += "#(";
        out += d;
        out += ") ";
      }
      out += rhs;
      out += ";\n";
    }
  }

  void ind(std::string& out, int n) { out.append(2 * n, ' '); }

  static bool isVariable(const any* a) {
    if (const io_decl* io = any_cast<const io_decl*>(a))
      return io->VpiObjectClass() != vpiSignalClass;
    return a && any_cast<const variables*>(a) != nullptr;
  }

  // The object an assignment target writes.
  const any* target(const any* lhs) {
    if (const ref_obj* r = any_cast<const ref_obj*>(lhs))
      return r->Actual_group();
    if (const hier_path* h = any_cast<const hier_path*>(lhs))
      if (h->Path_elems() && !h->Path_elems()->empty())
        return target(h->Path_elems()->front());
    return nullptr;
  }

  void stmt(const any* s, int depth, std::string& out, const ProcCtx& pc) {
    if (s == nullptr) {
      ind(out, depth);
      out += ";\n";
      return;
    }
    switch (s->UhdmType()) {
      case uhdmbegin:
      case uhdmnamed_begin: {
        const VectorOfany* stmts =
            s->UhdmType() == uhdmbegin
                ? any_cast<const begin*>(s)->Stmts()
                : any_cast<const named_begin*>(s)->Stmts();
        const scope* sc = any_cast<const scope*>(s);
        // (A VHDL-2019 sequential block declares constants, variables and
        // types, elaborated at each run of the block.)
        if (sc && ((sc->Variables() && !sc->Variables()->empty()) ||
                   (sc->Parameters() && !sc->Parameters()->empty()) ||
                   (sc->Param_assigns() && !sc->Param_assigns()->empty())))
          refuse(s, "declarations in a nested block");
        if (sc && sc->Typespecs())
          for (const typespec* ts : *sc->Typespecs())
            if (declaredType(ts)) refuse(s, "declarations in a nested block");
        ind(out, depth);
        out += "begin\n";
        if (stmts)
          for (const any* c : *stmts) stmt(c, depth + 1, out, pc);
        ind(out, depth);
        out += "end\n";
        return;
      }
      case uhdmassignment: {
        const assignment* a = any_cast<const assignment*>(s);
        if (a->Delay_control() || a->Waveform_elems() || a->Reject_time()) {
          waveform(a, depth, out, pc);
          return;
        }
        const any* tgt = target(a->Lhs());
        Ty lt = tyOf(a->Lhs());
        std::string rhs = ex(a->Rhs(), &lt);
        if (lt.rangedInt && tyOf(a->Rhs()).k == Ty::Int &&
            !tyOf(a->Rhs()).rangedInt && lt.hasWidth)
          rhs = sizeCast(lt.w, rhs);
        const bool blocking = a->VpiBlocking() || isVariable(tgt) || pc.comb;
        ind(out, depth);
        out += lhsText(a->Lhs()) + (blocking ? " = " : " <= ") + rhs + ";\n";
        return;
      }
      case uhdmif_stmt:
      case uhdmif_else: {
        const expr* cond = s->UhdmType() == uhdmif_stmt
                               ? any_cast<const if_stmt*>(s)->VpiCondition()
                               : any_cast<const if_else*>(s)->VpiCondition();
        const any* then = s->UhdmType() == uhdmif_stmt
                              ? any_cast<const if_stmt*>(s)->VpiStmt()
                              : any_cast<const if_else*>(s)->VpiStmt();
        ind(out, depth);
        out += "if (" + condition(cond) + ")\n";
        stmt(then, depth + 1, out, pc);
        if (s->UhdmType() == uhdmif_else) {
          ind(out, depth);
          out += "else\n";
          stmt(any_cast<const if_else*>(s)->VpiElseStmt(), depth + 1, out, pc);
        }
        return;
      }
      case uhdmcase_stmt: {
        const case_stmt* c = any_cast<const case_stmt*>(s);
        if (c->VpiCaseType() != vpiCaseExact)
          refuse(s, "matching case statement");
        Ty sel = tyOf(c->VpiCondition());
        ind(out, depth);
        out += "case (" + ex(c->VpiCondition()) + ")\n";
        bool hasDefault = false;
        // The choices of a VHDL case cover every value of the selector's
        // subtype; of an enumeration or an integer, without `others`, the
        // last alternative is the SystemVerilog default, so that no value
        // the SystemVerilog type has beyond them holds the targets.
        bool lastIsDefault = false;
        if (c->Case_items() && !c->Case_items()->empty() &&
            (sel.k == Ty::Enum || sel.k == Ty::Int || sel.k == Ty::Bool)) {
          const case_item* last = c->Case_items()->back();
          lastIsDefault = last->VpiExprs() && !last->VpiExprs()->empty();
        }
        if (c->Case_items())
          for (const case_item* ci : *c->Case_items()) {
            ind(out, depth + 1);
            if (lastIsDefault && ci == c->Case_items()->back()) {
              out += "default";
              hasDefault = true;
            } else if (ci->VpiExprs() == nullptr || ci->VpiExprs()->empty()) {
              out += "default";
              hasDefault = true;
            } else {
              std::string sep;
              for (const any* e : *ci->VpiExprs()) {
                if (any_cast<const range*>(e))
                  refuse(e, "range choice in a case statement");
                out += sep + ex(e, &sel);
                sep = ", ";
              }
            }
            out += ":\n";
            stmt(ci->Stmt(), depth + 2, out, pc);
          }
        if (!hasDefault) {
          // VHDL's choices cover every value; SystemVerilog does nothing
          // for a value they leave out (X, Z): the same.
        }
        ind(out, depth);
        out += "endcase\n";
        return;
      }
      case uhdmfor_stmt: {
        const for_stmt* f = any_cast<const for_stmt*>(s);
        const assignment* init =
            any_cast<const assignment*>(f->VpiForInitStmt());
        const assignment* inc = any_cast<const assignment*>(f->VpiForIncStmt());
        if (init == nullptr || inc == nullptr || f->VpiCondition() == nullptr)
          refuse(s, "loop over a range that is not an integer one");
        const any* var = init->Lhs();
        const ref_obj* vr = any_cast<const ref_obj*>(var);
        const any* va = vr ? vr->Actual_group() : var;
        if (va == nullptr || (va->UhdmType() != uhdmint_var &&
                              va->UhdmType() != uhdminteger_var))
          refuse(s, "loop over a range that is not an integer one");
        const std::string v = declName(va);
        // VHDL evaluates the range once, on entry; the SystemVerilog
        // condition is evaluated at each iteration.
        std::set<const any*> bound, written;
        objectsRead(f->VpiCondition(), bound);
        bound.erase(va);
        varsWritten(f->VpiStmt(), written);
        for (const any* b : inSourceOrder(bound))
          if (written.count(b))
            refuse(s, "loop whose body writes " + declName(b) +
                          ", a variable of its range (VHDL evaluates the "
                          "range once)");
        ind(out, depth);
        out += "for (int " + v + " = " + intOperand(init->Rhs()) + "; " +
               condition(f->VpiCondition()) + "; " + v + " = " +
               ex(inc->Rhs()) + ")\n";
        stmt(f->VpiStmt(), depth + 1, out, pc);
        return;
      }
      case uhdmwait_stmt: {
        if (!pc.timed)
          refuse(s, "wait statement in a process of a sensitivity list");
        wait(any_cast<const wait_stmt*>(s), depth, out);
        return;
      }
      case uhdmwhile_stmt: {
        const while_stmt* w = any_cast<const while_stmt*>(s);
        if (!w->VpiName().empty()) refuse(s, "labelled loop");
        ind(out, depth);
        out += "while (" + condition(w->VpiCondition()) + ")\n";
        stmt(w->VpiStmt(), depth + 1, out, pc);
        return;
      }
      case uhdmforever_stmt: {
        const forever_stmt* f = any_cast<const forever_stmt*>(s);
        if (!f->VpiName().empty()) refuse(s, "labelled loop");
        ind(out, depth);
        out += "forever\n";
        stmt(f->VpiStmt(), depth + 1, out, pc);
        return;
      }
      case uhdmbreak_stmt:
      case uhdmcontinue_stmt: {
        const bool brk = s->UhdmType() == uhdmbreak_stmt;
        const expr* cond = brk ? any_cast<const break_stmt*>(s)->Condition()
                               : any_cast<const continue_stmt*>(s)->Condition();
        const std::string_view label =
            brk ? any_cast<const break_stmt*>(s)->VhpiLoopLabelNameP()
                : any_cast<const continue_stmt*>(s)->VhpiLoopLabelNameP();
        if (!label.empty())
          refuse(s, std::string(brk ? "exit" : "next") + " of a named loop");
        ind(out, depth);
        if (cond) out += "if (" + condition(cond) + ") ";
        out += brk ? "break;\n" : "continue;\n";
        return;
      }
      case uhdmsys_func_call:
      case uhdmsys_task_call: {
        ind(out, depth);
        out += sysCall(any_cast<const tf_call*>(s)) + ";\n";
        return;
      }
      case uhdmimmediate_assert: {
        // VHDL reports when the condition is false; an assertion of
        // SystemVerilog depends on the tool's assertion control.
        const immediate_assert* a = any_cast<const immediate_assert*>(s);
        if (a->Stmt()) refuse(s, "assertion with a pass statement");
        ind(out, depth);
        out += "if (!(" + condition(a->Expr()) + "))\n";
        const any* fail = a->Else_stmt();
        if (fail == nullptr) {
          ind(out, depth + 1);
          out += "$error(\"Assertion violation.\");\n";
        } else {
          stmt(fail, depth + 1, out, pc);
        }
        return;
      }
      case uhdmtask_call: {
        const task_call* t = any_cast<const task_call*>(s);
        const std::string fn =
            t->Task() ? std::string(t->Task()->VpiFullName()) : std::string();
        if (fn == "std@env.finish" || fn == "std@env.stop") {
          ind(out, depth);
          out += fn == "std@env.finish" ? "$finish;\n" : "$stop;\n";
          return;
        }
        // std.textio's (predefined, no declaration in the model), and
        // std_logic_1164's of std_ulogic values.
        if ((t->Task() == nullptr ||
             fn.rfind("ieee@std_logic_1164.", 0) == 0) &&
            textioCall(t, depth, out))
          return;
        if (t->Task() == nullptr)
          refuse(s, "call of procedure " + std::string(t->VpiName()) +
                        " that is not resolved");
        if (!userSub(t->Task()))
          refuse(s, "call of procedure " + std::string(t->VpiName()) +
                        " of a library (not translated yet)");
        if (inlined(t->Task())) {
          inlineCall(t, depth, out, pc);
          return;
        }
        const std::string n = specialized(t->Task()) ? specialize(t->Task(), t)
                                                     : qualName(t->Task());
        ind(out, depth);
        out += n + "(" + callArgs(t->Task(), t) + ");\n";
        return;
      }
      case uhdmreturn_stmt: {
        const return_stmt* r = any_cast<const return_stmt*>(s);
        if (m_subDepth == 0 && m_returnLabel.empty())
          refuse(s, "return statement outside a subprogram");
        ind(out, depth);
        if (r->VpiCondition() == nullptr) {
          out += m_returnLabel.empty()
                     ? "return;\n"
                     : "disable " + m_returnLabel.back() + ";\n";
          return;
        }
        if (m_retTy.k == Ty::Unknown)
          refuse(s, "return of a value outside a function");
        Ty rt = m_retTy;
        std::string v = rt.k == Ty::Int ? intOperand(r->VpiCondition())
                                        : ex(r->VpiCondition(), &rt);
        if (rt.rangedInt && tyOf(r->VpiCondition()).k == Ty::Int &&
            !tyOf(r->VpiCondition()).rangedInt && rt.hasWidth)
          v = sizeCast(rt.w, v);
        out += "return " + v + ";\n";
        return;
      }
      case uhdmnull_stmt:
        ind(out, depth);
        out += ";\n";
        return;
      default:
        break;
    }
    refuse(s, "statement of class " + std::string(UhdmName(s->UhdmType())));
  }

  // The variables of `vars` a statement may read before writing them whole
  // (into `early`), given those written whole on every path to it (`def`,
  // updated).  A part written first keeps the other parts' values: a read.
  // What is written on every path: whole variables, and elements of a
  // constant index.
  struct Defined {
    std::set<const any*> whole;
    std::set<std::pair<const any*, int64_t>> elems;
  };

  void earlyReads(const any* s, const std::set<const any*>& vars, Defined& def,
                  std::set<const any*>& early) {
    if (s == nullptr) return;
    auto read = [&](const any* x) {
      std::set<const any*> r;
      std::set<std::pair<const any*, int64_t>> el;
      objectsRead(x, r, &el);
      for (const any* o : r)
        if (vars.count(o) && !def.whole.count(o)) early.insert(o);
      for (const auto& e : el)
        if (vars.count(e.first) && !def.whole.count(e.first) &&
            !def.elems.count(e))
          early.insert(e.first);
    };
    auto meet = [](Defined& a, const Defined& b) {
      for (auto it = a.whole.begin(); it != a.whole.end();)
        it = b.whole.count(*it) ? std::next(it) : a.whole.erase(it);
      for (auto it = a.elems.begin(); it != a.elems.end();)
        it = b.elems.count(*it) || b.whole.count(it->first) ? std::next(it)
                                                            : a.elems.erase(it);
    };
    switch (s->UhdmType()) {
      case uhdmbegin:
      case uhdmnamed_begin: {
        const VectorOfany* stmts =
            s->UhdmType() == uhdmbegin
                ? any_cast<const begin*>(s)->Stmts()
                : any_cast<const named_begin*>(s)->Stmts();
        if (stmts)
          for (const any* c : *stmts) earlyReads(c, vars, def, early);
        return;
      }
      case uhdmassignment: {
        const assignment* a = any_cast<const assignment*>(s);
        read(a->Rhs());
        const any* lhs = a->Lhs();
        std::function<void(const any*)> indexes = [&](const any* e) {
          if (const bit_select* b = any_cast<const bit_select*>(e))
            read(b->VpiIndex());
          if (const part_select* p = any_cast<const part_select*>(e)) {
            read(p->Left_range());
            read(p->Right_range());
          }
          if (const hier_path* h = any_cast<const hier_path*>(e))
            if (h->Path_elems())
              for (const any* pe : *h->Path_elems()) indexes(pe);
        };
        indexes(lhs);
        const any* obj = writtenObject(lhs);
        if (obj == nullptr || !vars.count(obj)) return;
        int64_t i;
        if (lhs->UhdmType() == uhdmref_obj) {
          def.whole.insert(obj);
        } else if (const bit_select* b = any_cast<const bit_select*>(lhs);
                   b && constEval(b->VpiIndex(), i)) {
          def.elems.emplace(obj, i);
        } else if (!def.whole.count(obj)) {
          early.insert(obj);
        }
        return;
      }
      case uhdmif_stmt: {
        const if_stmt* i = any_cast<const if_stmt*>(s);
        read(i->VpiCondition());
        Defined d = def;
        earlyReads(i->VpiStmt(), vars, d, early);
        return;
      }
      case uhdmif_else: {
        const if_else* i = any_cast<const if_else*>(s);
        read(i->VpiCondition());
        Defined d1 = def, d2 = def;
        earlyReads(i->VpiStmt(), vars, d1, early);
        earlyReads(i->VpiElseStmt(), vars, d2, early);
        meet(d1, d2);
        def = d1;
        return;
      }
      case uhdmcase_stmt: {
        const case_stmt* c = any_cast<const case_stmt*>(s);
        read(c->VpiCondition());
        if (c->Case_items() == nullptr || c->Case_items()->empty()) return;
        Defined all;
        bool first = true;
        for (const case_item* ci : *c->Case_items()) {
          if (ci->VpiExprs())
            for (const any* e : *ci->VpiExprs()) read(e);
          Defined d = def;
          earlyReads(ci->Stmt(), vars, d, early);
          if (first)
            all = d;
          else
            meet(all, d);
          first = false;
        }
        def = all;
        return;
      }
      case uhdmfor_stmt: {
        const for_stmt* f = any_cast<const for_stmt*>(s);
        if (const assignment* a =
                any_cast<const assignment*>(f->VpiForInitStmt()))
          read(a->Rhs());
        read(f->VpiCondition());
        Defined d = def;
        earlyReads(f->VpiStmt(), vars, d, early);
        return;
      }
      default:
        return;
    }
  }

  // The variables a statement writes, wholly or in part.
  void varsWritten(const any* s, std::set<const any*>& w) {
    if (s == nullptr) return;
    switch (s->UhdmType()) {
      case uhdmbegin:
      case uhdmnamed_begin: {
        const VectorOfany* stmts =
            s->UhdmType() == uhdmbegin
                ? any_cast<const begin*>(s)->Stmts()
                : any_cast<const named_begin*>(s)->Stmts();
        if (stmts)
          for (const any* c : *stmts) varsWritten(c, w);
        return;
      }
      case uhdmassignment: {
        const assignment* a = any_cast<const assignment*>(s);
        const any* tgt = writtenObject(a->Lhs());
        if (isVariable(tgt)) w.insert(tgt);
        return;
      }
      case uhdmif_stmt:
        varsWritten(any_cast<const if_stmt*>(s)->VpiStmt(), w);
        return;
      case uhdmif_else:
        varsWritten(any_cast<const if_else*>(s)->VpiStmt(), w);
        varsWritten(any_cast<const if_else*>(s)->VpiElseStmt(), w);
        return;
      case uhdmcase_stmt: {
        const case_stmt* c = any_cast<const case_stmt*>(s);
        if (c->Case_items())
          for (const case_item* ci : *c->Case_items())
            varsWritten(ci->Stmt(), w);
        return;
      }
      case uhdmfor_stmt:
        varsWritten(any_cast<const for_stmt*>(s)->VpiStmt(), w);
        return;
      default:
        return;
    }
  }

  // The object an assignment target writes, whole or in part.
  const any* writtenObject(const any* lhs) {
    if (const bit_select* b = any_cast<const bit_select*>(lhs))
      return b->Actual_group();
    if (const part_select* p = any_cast<const part_select*>(lhs))
      return p->Actual_group();
    if (const hier_path* h = any_cast<const hier_path*>(lhs))
      if (h->Path_elems() && !h->Path_elems()->empty())
        return writtenObject(h->Path_elems()->front());
    return target(lhs);
  }

  std::string lhsText(const any* l) {
    const any* was = m_target;
    m_target = l;
    std::string s = ex(l);
    m_target = was;
    return s;
  }

  // A VHDL condition (a boolean) as a SystemVerilog one.
  std::string condition(const any* c) {
    Ty t = tyOf(c);
    if (t.k == Ty::Bit) return "(" + ex(c) + ") === 1'b1";
    return ex(c);
  }

  // ---------------------------------------------------------- processes
  // The signals an expression or a statement reads, and those it writes.
  void reads(const any* x, std::set<const any*>& r) {
    if (x == nullptr) return;
    switch (x->UhdmType()) {
      case uhdmref_obj: {
        const any* a = any_cast<const ref_obj*>(x)->Actual_group();
        // A signal formal of an inlined procedure: its actual.
        if (auto it = m_substActual.find(a); it != m_substActual.end()) {
          reads(it->second, r);
          return;
        }
        if (a && (any_cast<const nets*>(a) || any_cast<const ports*>(a)))
          r.insert(a);
        return;
      }
      case uhdmbit_select: {
        const bit_select* b = any_cast<const bit_select*>(x);
        if (const any* a = b->Actual_group())
          if (any_cast<const nets*>(a)) r.insert(a);
        reads(b->VpiIndex(), r);
        return;
      }
      case uhdmpart_select: {
        const part_select* p = any_cast<const part_select*>(x);
        if (const any* a = p->Actual_group())
          if (any_cast<const nets*>(a)) r.insert(a);
        reads(p->Left_range(), r);
        reads(p->Right_range(), r);
        return;
      }
      case uhdmhier_path: {
        const hier_path* h = any_cast<const hier_path*>(x);
        if (h->Path_elems() && !h->Path_elems()->empty())
          reads(h->Path_elems()->front(), r);
        return;
      }
      case uhdmoperation:
        for (const any* o : operands(any_cast<const operation*>(x)))
          reads(o, r);
        return;
      case uhdmtagged_pattern:
        reads(any_cast<const tagged_pattern*>(x)->Pattern(), r);
        return;
      case uhdmfunc_call: {
        const func_call* f = any_cast<const func_call*>(x);
        if (f->Tf_call_args())
          for (const any* a : *f->Tf_call_args()) reads(a, r);
        return;
      }
      case uhdmattribute_name:
        reads(any_cast<const attribute_name*>(x)->Prefix(), r);
        return;
      default:
        return;
    }
  }

  // The objects of a set by their position in the source, then their name:
  // a refusal names the first, the same from run to run.
  static std::vector<const any*> inSourceOrder(
      const std::set<const any*>& objs) {
    std::vector<const any*> v(objs.begin(), objs.end());
    std::sort(v.begin(), v.end(), [](const any* x, const any* y) {
      return std::make_tuple(x->VpiLineNo(), x->VpiColumnNo(), x->VpiName()) <
             std::make_tuple(y->VpiLineNo(), y->VpiColumnNo(), y->VpiName());
    });
    return v;
  }

  void stmtSignals(const any* s, std::set<const any*>& rd,
                   std::set<const any*>& wr) {
    if (s == nullptr) return;
    switch (s->UhdmType()) {
      case uhdmbegin:
      case uhdmnamed_begin: {
        const VectorOfany* stmts =
            s->UhdmType() == uhdmbegin
                ? any_cast<const begin*>(s)->Stmts()
                : any_cast<const named_begin*>(s)->Stmts();
        if (stmts)
          for (const any* c : *stmts) stmtSignals(c, rd, wr);
        return;
      }
      case uhdmassignment: {
        const assignment* a = any_cast<const assignment*>(s);
        reads(a->Rhs(), rd);
        const any* tgt = target(a->Lhs());
        if (tgt && !isVariable(tgt)) wr.insert(tgt);
        // An index of the target is read.
        std::set<const any*> idx;
        if (const bit_select* b = any_cast<const bit_select*>(a->Lhs()))
          reads(b->VpiIndex(), rd);
        if (const part_select* p = any_cast<const part_select*>(a->Lhs())) {
          reads(p->Left_range(), rd);
          reads(p->Right_range(), rd);
        }
        return;
      }
      case uhdmif_stmt:
        reads(any_cast<const if_stmt*>(s)->VpiCondition(), rd);
        stmtSignals(any_cast<const if_stmt*>(s)->VpiStmt(), rd, wr);
        return;
      case uhdmif_else:
        reads(any_cast<const if_else*>(s)->VpiCondition(), rd);
        stmtSignals(any_cast<const if_else*>(s)->VpiStmt(), rd, wr);
        stmtSignals(any_cast<const if_else*>(s)->VpiElseStmt(), rd, wr);
        return;
      case uhdmcase_stmt: {
        const case_stmt* c = any_cast<const case_stmt*>(s);
        reads(c->VpiCondition(), rd);
        if (c->Case_items())
          for (const case_item* ci : *c->Case_items()) {
            if (ci->VpiExprs())
              for (const any* e : *ci->VpiExprs()) reads(e, rd);
            stmtSignals(ci->Stmt(), rd, wr);
          }
        return;
      }
      case uhdmfor_stmt: {
        const for_stmt* f = any_cast<const for_stmt*>(s);
        reads(f->VpiCondition(), rd);
        stmtSignals(f->VpiStmt(), rd, wr);
        return;
      }
      case uhdmwhile_stmt: {
        const while_stmt* w = any_cast<const while_stmt*>(s);
        reads(w->VpiCondition(), rd);
        stmtSignals(w->VpiStmt(), rd, wr);
        return;
      }
      case uhdmforever_stmt:
        stmtSignals(any_cast<const forever_stmt*>(s)->VpiStmt(), rd, wr);
        return;
      default:
        return;
    }
  }

  // The clock edge of a condition: rising_edge(c) / falling_edge(c).
  const any* edgeOf(const any* cond, bool& rising) {
    const func_call* f = any_cast<const func_call*>(cond);
    if (f == nullptr) return nullptr;
    const std::string fn = ieeeFunction(f);
    if (fn != "std_logic_1164.rising_edge" &&
        fn != "std_logic_1164.falling_edge")
      return nullptr;
    rising = fn == "std_logic_1164.rising_edge";
    if (f->Tf_call_args() == nullptr || f->Tf_call_args()->size() != 1)
      return nullptr;
    const ref_obj* r = any_cast<const ref_obj*>(f->Tf_call_args()->front());
    return r ? r->Actual_group() : nullptr;
  }

  // `rst = '1'` / `rst = '0'`: the reset and its active level.
  const any* resetOf(const any* cond, bool& high) {
    const operation* o = any_cast<const operation*>(cond);
    if (o == nullptr || o->VpiOpType() != vpiEqOp) return nullptr;
    std::vector<const any*> ops = operands(o);
    const ref_obj* r = any_cast<const ref_obj*>(ops.at(0));
    const constant* c = any_cast<const constant*>(ops.at(1));
    if (r == nullptr || c == nullptr || tyOf(r).k != Ty::Bit) return nullptr;
    if (c->VpiDecompile() == "'1'") {
      high = true;
    } else if (c->VpiDecompile() == "'0'") {
      high = false;
    } else {
      return nullptr;
    }
    return r->Actual_group();
  }

  // Whether the body of a process has the clocked template.
  bool clocked(const any* body) {
    const any* top = only(body);
    bool rising = true, high = true;
    if (const if_stmt* is = any_cast<const if_stmt*>(top))
      return edgeOf(is->VpiCondition(), rising) != nullptr;
    if (const if_else* ie = any_cast<const if_else*>(top)) {
      const if_stmt* el = any_cast<const if_stmt*>(ie->VpiElseStmt());
      return el && resetOf(ie->VpiCondition(), high) &&
             edgeOf(el->VpiCondition(), rising);
    }
    return false;
  }

  static const any* only(const any* s) {
    // The one statement of a block.
    while (s &&
           (s->UhdmType() == uhdmbegin || s->UhdmType() == uhdmnamed_begin)) {
      const VectorOfany* v = s->UhdmType() == uhdmbegin
                                 ? any_cast<const begin*>(s)->Stmts()
                                 : any_cast<const named_begin*>(s)->Stmts();
      if (v == nullptr || v->size() != 1) return s;
      s = v->front();
    }
    return s;
  }

  std::set<std::string> m_unitNames;
  // The unit's types: SystemVerilog has one name space of a module's
  // types and objects (VHDL lets a process's variable hide a type).
  std::set<std::string> m_unitTypeNames;

  // A string literal of SystemVerilog.
  static std::string svString(std::string_view v) {
    std::string s = "\"";
    for (char c : v) {
      if (c == '"' || c == '\\') s += '\\';
      if (c == '\n') {
        s += "\\n";
        continue;
      }
      s += c;
    }
    return s + "\"";
  }

  // A report or the message of an assertion: $display, $info, $warning,
  // $error or $fatal of a format string and its values.
  std::string sysCall(const tf_call* c) {
    const std::string n(c->VpiName());
    if (n != "$display" && n != "$write" && n != "$info" && n != "$warning" &&
        n != "$error" && n != "$fatal")
      refuse(c, "call of " + n);
    std::vector<const any*> args;
    if (c->Tf_call_args())
      for (const any* a : *c->Tf_call_args()) args.push_back(a);
    std::string fmt;
    std::string s = n + "(";
    // $fatal's first argument is its finish number (the model's, else 1).
    if (n == "$fatal") {
      const constant* k =
          args.empty() ? nullptr : any_cast<const constant*>(args.front());
      if (k && k->VpiConstType() != vpiStringConst) {
        s += ex(k);
        args.erase(args.begin());
      } else {
        s += "1";
      }
    }
    size_t next = 0;
    if (!args.empty()) {
      const constant* f = any_cast<const constant*>(args.front());
      if (f == nullptr || f->VpiConstType() != vpiStringConst)
        refuse(c, "report of a message that is not a string");
      fmt = constString(f);
      next = 1;
    }
    // Each value takes the conversion its specifier names, rewritten as
    // VHDL writes the image of the value.
    std::string nf, vals;
    for (size_t i = 0; i < fmt.size(); i++) {
      if (fmt[i] != '%') {
        nf += fmt[i];
        continue;
      }
      size_t j = i + 1;
      while (j < fmt.size() &&
             (std::isdigit(static_cast<unsigned char>(fmt[j])) != 0))
        j++;
      if (j >= fmt.size()) {
        nf += fmt.substr(i);
        break;
      }
      if (fmt[j] == '%') {
        nf += "%%";
        i = j;
        continue;
      }
      if (next >= args.size())
        refuse(c, "report of fewer values than its format");
      const any* a = args[next++];
      std::string v;
      nf += imageFormat(a, fmt[j], v);
      vals += ", " + v;
      i = j;
    }
    if (next != args.size()) refuse(c, "report of more values than its format");
    if (next > 0) s += (n == "$fatal" ? ", " : "") + svString(nf) + vals;
    return s + ")";
  }

  // The conversion of a value of a report, and the value (`v`), as VHDL
  // writes its image: %0d of an integer; a time in fs (LRM 5.2.4.1: its
  // primary unit); a real as %.15g (the image is implementation defined;
  // nvc's); an enumeration value its literal, a basic identifier in lower
  // case; a bit quoted, '1'.  `conv`: the model's conversion (d, s of
  // T'IMAGE(x) or of TO_STRING(x), t of a time, f of a real, b and h of a
  // vector).
  std::string imageFormat(const any* a, char conv, std::string& v) {
    const any* x = a;
    const typespec* prefixTs = nullptr;
    bool toString = false;  // TO_STRING: a character is not quoted
    bool image = false;     // T'IMAGE: a character is quoted
    // T'IMAGE(x), TO_STRING(x): the image of x (of the type of x).
    if (const attribute_name* an = any_cast<const attribute_name*>(a);
        an && lower(an->VpiName()) == "image") {
      if (an->Arguments() == nullptr || an->Arguments()->size() != 1)
        refuse(a, "attribute image of no value in a report");
      x = an->Arguments()->front();
      image = true;
      conv = 's';
      if (const ref_typespec* rt = any_cast<const ref_typespec*>(an->Prefix()))
        prefixTs = rt->Actual_typespec();
    } else if (const func_call* f = any_cast<const func_call*>(a);
               f && lower(f->VpiName()) == "to_string") {
      if (f->Tf_call_args() == nullptr || f->Tf_call_args()->size() != 1)
        refuse(a, "to_string of more than one value in a report");
      x = f->Tf_call_args()->front();
      conv = 's';
      toString = true;
    }
    if (conv == 's' && x->UhdmType() == uhdmconstant &&
        any_cast<const constant*>(x)->VpiConstType() == vpiStringConst) {
      v = svString(constString(any_cast<const constant*>(x)));
      return "%s";
    }
    // TRUE, FALSE (a literal the model keeps as a bit).
    if (const constant* k = any_cast<const constant*>(x)) {
      const std::string d = lower(k->VpiDecompile());
      if (d == "true" || d == "false") {
        v = svString(d);
        return "%s";
      }
    }
    // A value the model folded to its position (BIT'IMAGE(a'SUBTYPE'LEFT)
    // is of the constant 0): the literal of the prefix type there.
    if (const constant* k = any_cast<const constant*>(x); k && prefixTs) {
      int64_t pos;
      if (intValue(k, pos)) {
        if (bitType(prefixTs) && (pos == 0 || pos == 1)) {
          v = svString(pos ? "'1'" : "'0'");
          return "%s";
        }
        if (const enum_typespec* et =
                any_cast<const enum_typespec*>(prefixTs)) {
          if (et->Enum_consts() == nullptr || pos < 0 ||
              pos >= static_cast<int64_t>(et->Enum_consts()->size()))
            refuse(a, "image of a position out of its enumeration");
          std::string n(et->Enum_consts()->at(pos)->VpiName());
          if (!n.empty() && n.front() != '\\' && n.front() != '\'')
            n = lower(n);
          v = svString(n);
          return "%s";
        }
      }
    }
    // Of a scalar, the image is that of its type, whatever conversion the
    // model guessed (%t of time'image(t1 - t0) / 1 ps).
    const Ty t = tyOf(x);
    const bool digits = conv == 'h' || conv == 'o';
    switch (t.k) {
      case Ty::Int:
        if (digits) break;
        v = intOperand(x);
        return "%0d";
      case Ty::Time:
        if (digits) break;
        v = ex(x);
        return "%0d fs";
      case Ty::Real:
        if (digits) break;
        v = ex(x);
        return "%.15g";
      case Ty::Bool:
        if (conv != 's' && conv != 'b') break;
        // (Strings, not literals: a literal would be padded to the
        // longer one.)
        v = "(" + ex(x) + R"( ? string'("true") : string'("false")))";
        return "%s";
      case Ty::Bit: {
        // Of BIT alone: std_ulogic's 'U' and 'X' are one x.  (Of BIT'IMAGE,
        // of an element of a BIT_VECTOR.)
        const typespec* bts = t.ts;
        if (bts == nullptr && prefixTs) bts = prefixTs;
        if (bts == nullptr)
          if (const bit_select* b = any_cast<const bit_select*>(x))
            bts = objTs(b->Actual_group());
        if (conv == 'h' || conv == 'o') break;
        // Of std_ulogic: x and z as 'X' and 'Z'; 'U', 'W' and '-', of no
        // SystemVerilog value, are x ('X'), 'L' and 'H' 0 and 1.
        v = bitType(bts) ? ex(x) : upper("%b", ex(x));
        const char* f = bitType(bts) ? "%b" : "%s";
        // T'IMAGE quotes the character; TO_STRING (the model's %b of it) does
        // not.
        return toString || conv == 'b' ? f : "'" + std::string(f) + "'";
      }
      case Ty::Vec:
        // TO_STRING: the bits; TO_HSTRING, TO_OSTRING: the digits, in upper
        // case, of the value padded to a whole digit on the left, with 0 (of
        // a signed vector: with its sign).  Of std_ulogic: as a bit above;
        // a digit of an X or a Z bit is X or Z (VHDL's is X but for one of
        // four Z bits).
        if (conv == 'b') {
          if (bitType(t.ts) && !t.numeric) {
            v = ex(x);
            return "%b";
          }
          v = upper("%b", ex(x));
          return "%s";
        }
        if (conv == 'h' || conv == 'o') {
          const int64_t dw = conv == 'h' ? 4 : 3;
          if (!t.hasWidth || !t.w.isConst())
            refuse(a, "image in digits of a vector of no known length");
          std::string e = ex(x);
          const int64_t padded = (t.w.c + dw - 1) / dw * dw;
          if (t.numeric && t.sign && padded != t.w.c)
            e = sizeCast(Lin::of(padded), "$signed(" + e + ")");
          v = upper(conv == 'h' ? "%h" : "%o", e);
          return "%s";
        }
        break;
      case Ty::Enum:
        if (conv != 's') break;
        return enumImage(x, t, v);
      // A string (a line): its characters.
      case Ty::Str:
        if (conv != 's') break;
        v = ex(x);
        return "%s";
      // A character: itself, quoted in its image ('a'); the model's
      // CHARACTER'IMAGE(c) is c of conversion d.
      case Ty::Char:
        v = ex(x, &t);
        return image || conv == 'd' ? "'%c'" : "%c";
      default:
        break;
    }
    refuse(a, "image of a value in a report (not translated yet)");
  }

  // The image of an enumeration value: its literal, by a choice of each.
  std::string enumImage(const any* x, const Ty& t, std::string& v) {
    const enum_typespec* et = any_cast<const enum_typespec*>(t.ts);
    if (et == nullptr || et->Enum_consts() == nullptr ||
        et->Enum_consts()->empty() || et->Enum_consts()->size() > 64)
      refuse(x,
             "image of an enumeration value of a type of no literals, or "
             "of more than 64");
    const std::string e = ex(x);
    std::string r;
    std::string last;
    for (const enum_const* ec : *et->Enum_consts()) {
      std::string n(ec->VpiName());
      // A basic identifier, in lower case (LRM 5.7); a character literal
      // or an extended identifier, as it is.
      if (!n.empty() && n.front() != '\\' && n.front() != '\'') n = lower(n);
      if (ec != et->Enum_consts()->back())
        r += "(" + e + " == " + qualName(ec) + ") ? string'(" + svString(n) +
             ") : ";
      else
        last = "string'(" + svString(n) + ")";
    }
    v = "(" + r + last + ")";
    return "%s";
  }

  // The value of a string constant.
  static std::string constString(const constant* c) {
    std::string_view v = c->VpiValue();
    if (v.rfind("STRING:", 0) == 0) v.remove_prefix(7);
    return std::string(v);
  }

  // A time literal (12 ns) as a SystemVerilog one.
  std::string timeLiteral(const any* x) {
    const constant* c = any_cast<const constant*>(x);
    if (c != nullptr) {
      std::string d;
      for (char ch : c->VpiDecompile())
        if (!std::isspace(static_cast<unsigned char>(ch)))
          d += static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
      size_t u = 0;
      while (u < d.size() &&
             (std::isdigit(static_cast<unsigned char>(d[u])) || d[u] == '.'))
        u++;
      const std::string num = d.substr(0, u), unit = d.substr(u);
      if (!num.empty() && num.find_first_of("0123456789") == 0) {
        if (unit == "fs" || unit == "ps" || unit == "ns" || unit == "us" ||
            unit == "ms")
          return num + unit;
        if (unit == "sec") return num + "s";
        if ((unit == "min" || unit == "hr") &&
            num.find('.') == std::string::npos)
          return std::to_string(std::stoll(num) * (unit == "min" ? 60 : 3600)) +
                 "s";
      }
    }
    int64_t fs;
    if (timeFs(c, fs)) return std::to_string(fs);
    refuse(x, "delay that is not a time literal");
  }

  // The value of a physical literal of TIME (12 ns, 1.5 us, 2 hr) in
  // femtoseconds, exactly: false for one that is not a whole number of them
  // or that 64 bits cannot hold.
  static bool timeFs(const constant* c, int64_t& fs) {
    if (c == nullptr || c->VpiConstType() != vpiTimeConst) return false;
    std::string d;
    for (char ch : c->VpiDecompile())
      if (!std::isspace(static_cast<unsigned char>(ch)) && ch != '_')
        d += static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
    size_t u = d.size();
    while (u > 0 && std::isalpha(static_cast<unsigned char>(d[u - 1]))) u--;
    const std::string unit = d.substr(u);
    std::string num = d.substr(0, u);
    int64_t mult = 1;
    int exp10 = 0;
    if (unit == "fs") {
      exp10 = 0;
    } else if (unit == "ps") {
      exp10 = 3;
    } else if (unit == "ns") {
      exp10 = 6;
    } else if (unit == "us") {
      exp10 = 9;
    } else if (unit == "ms") {
      exp10 = 12;
    } else if (unit == "sec") {
      exp10 = 15;
    } else if (unit == "min") {
      exp10 = 15;
      mult = 60;
    } else if (unit == "hr") {
      exp10 = 15;
      mult = 3600;
    } else {
      return false;
    }
    if (num.empty()) num = "1";  // a unit alone: one of it
    // digits[.digits][e[+|-]digits]
    std::string digits;
    size_t i = 0;
    while (i < num.size() && std::isdigit(static_cast<unsigned char>(num[i])))
      digits += num[i++];
    if (digits.empty()) return false;
    if (i < num.size() && num[i] == '.') {
      i++;
      const size_t f = i;
      while (i < num.size() && std::isdigit(static_cast<unsigned char>(num[i])))
        digits += num[i++];
      if (i == f) return false;
      exp10 -= static_cast<int>(i - f);
    }
    if (i < num.size() && num[i] == 'e') {
      i++;
      bool neg = false;
      if (i < num.size() && (num[i] == '+' || num[i] == '-'))
        neg = num[i++] == '-';
      const size_t f = i;
      int e = 0;
      while (i < num.size() &&
             std::isdigit(static_cast<unsigned char>(num[i]))) {
        e = e * 10 + (num[i++] - '0');
        if (e > 100) return false;
      }
      if (i == f) return false;
      exp10 += neg ? -e : e;
    }
    if (i != num.size()) return false;
    // digits * 10^exp10 * mult, a whole number.
    while (exp10 < 0 && digits.size() > 1 && digits.back() == '0') {
      digits.pop_back();
      exp10++;
    }
    int64_t v = 0;
    for (char ch : digits)
      if (!mul64(v, 10, v) || !add64(v, ch - '0', v)) return false;
    if (exp10 < 0) {
      if (v != 0) return false;  // below the resolution
      exp10 = 0;
    }
    for (int k = 0; k < exp10; k++)
      if (!mul64(v, 10, v)) return false;
    if (!mul64(v, mult, v)) return false;
    fs = v;
    return true;
  }

  // A TIME value: its femtoseconds (the unit of the translation).
  static std::string fsLiteral(int64_t fs) {
    if (fs == INT64_MIN) return "longint'(64'h8000000000000000)";
    if (fs < 0) return "(-64'sd" + std::to_string(-fs) + ")";
    return "64'sd" + std::to_string(fs);
  }

  // A real literal as SystemVerilog writes it (a based one is refused).
  std::string realLiteral(const constant* c) {
    std::string d;
    for (char ch : c->VpiDecompile())
      if (ch != '_')
        d += static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
    // [-]digits.digits[e[+|-]digits]
    size_t i = !d.empty() && d[0] == '-' ? 1 : 0;
    auto digits = [&]() {
      const size_t f = i;
      while (i < d.size() && std::isdigit(static_cast<unsigned char>(d[i])))
        i++;
      return i > f;
    };
    bool ok = digits() && i < d.size() && d[i++] == '.' && digits();
    if (ok && i < d.size() && d[i] == 'e') {
      i++;
      if (i < d.size() && (d[i] == '+' || d[i] == '-')) i++;
      ok = digits();
    }
    if (!ok || i != d.size()) refuse(c, "real literal " + d);
    return d[0] == '-' ? "(" + d + ")" : d;
  }

  // The value of a static TIME expression, in femtoseconds: of physical
  // literals, constants, generics and integer literals.  False where it is
  // not known (a variable, a signal, now).  A generic takes its value in
  // `env` (by name), else its default; `gens` collects those it reads.
  using GenericEnv = std::map<std::string, int64_t>;
  bool timeEval(const any* x, int64_t& fs, const GenericEnv* env = nullptr,
                std::set<std::string>* gens = nullptr, int depth = 0) {
    if (x == nullptr || depth > 32) return false;
    if (const constant* c = any_cast<const constant*>(x)) return timeFs(c, fs);
    if (const ref_obj* r = any_cast<const ref_obj*>(x)) {
      // A formal of an inlined procedure: its actual at that call.
      if (auto it = m_formalActual.find(r->Actual_group());
          it != m_formalActual.end())
        return timeEval(it->second, fs, env, gens, depth + 1);
      const parameter* p = any_cast<const parameter*>(r->Actual_group());
      if (p == nullptr) return false;
      if (!p->VpiLocalParam()) {
        const std::string n = lower(p->VpiName());
        if (gens) gens->insert(n);
        if (env)
          if (auto it = env->find(n); it != env->end()) {
            fs = it->second;
            return true;
          }
      }
      const scope* sc = any_cast<const scope*>(p->VpiParent());
      if (sc == nullptr) return false;
      for (const auto& [q, pa] : paramAssigns(sc))
        if (q == p) return timeEval(pa->Rhs(), fs, env, gens, depth + 1);
      return false;
    }
    const operation* o = any_cast<const operation*>(x);
    if (o == nullptr) return false;
    std::vector<const any*> ops = operands(o);
    const int op = o->VpiOpType();
    int64_t a = 0, b = 0;
    if (ops.size() == 1) {
      if (!timeEval(ops[0], a, env, gens, depth + 1)) return false;
      if (op == vpiPlusOp) {
        fs = a;
        return true;
      }
      if (op == vpiMinusOp && a != INT64_MIN) {
        fs = -a;
        return true;
      }
      return false;
    }
    if (ops.size() != 2) return false;
    // A time by a real literal: in double, rounded a half away from 0.
    auto real = [](const any* y, double& r) {
      const constant* c = any_cast<const constant*>(y);
      if (c == nullptr || c->VpiConstType() != vpiRealConst) return false;
      std::string d;
      for (char ch : c->VpiDecompile())
        if (ch != '_') d += ch;
      if (d.find('#') != std::string::npos) return false;
      try {
        r = std::stod(d);
      } catch (...) {
        return false;
      }
      return true;
    };
    double rv = 0;
    if ((op == vpiMultOp || op == vpiDivOp) && real(ops[1], rv) &&
        timeEval(ops[0], a, env, gens, depth + 1)) {
      const double v = op == vpiMultOp ? static_cast<double>(a) * rv
                                       : static_cast<double>(a) / rv;
      if (!(std::fabs(v) < 9.0e18)) return false;
      fs = std::llround(v);
      return true;
    }
    if (op == vpiMultOp && real(ops[0], rv) &&
        timeEval(ops[1], b, env, gens, depth + 1)) {
      const double v = rv * static_cast<double>(b);
      if (!(std::fabs(v) < 9.0e18)) return false;
      fs = std::llround(v);
      return true;
    }
    switch (op) {
      case vpiAddOp:
        return timeEval(ops[0], a, env, gens, depth + 1) &&
               timeEval(ops[1], b, env, gens, depth + 1) && add64(a, b, fs);
      case vpiSubOp:
        return timeEval(ops[0], a, env, gens, depth + 1) &&
               timeEval(ops[1], b, env, gens, depth + 1) && sub64(a, b, fs);
      case vpiMultOp:
        if (timeEval(ops[0], a, env, gens, depth + 1))
          return constEval(ops[1], b) && mul64(a, b, fs);
        return constEval(ops[0], a) &&
               timeEval(ops[1], b, env, gens, depth + 1) && mul64(a, b, fs);
      case vpiDivOp:
        if (!timeEval(ops[0], a, env, gens, depth + 1) ||
            !constEval(ops[1], b) || b == 0 || (a == INT64_MIN && b == -1))
          return false;
        fs = a / b;
        return true;
      default:
        return false;
    }
  }

  // The delay of a wait for or of a waveform element: its SystemVerilog
  // text, and its value.  A literal keeps its unit (12ns); another
  // static time is its expression, in femtoseconds.  One that is not static is
  // refused: were it 0, the wait would be a delta cycle, which
  // SystemVerilog does not count.
  std::string delayOf(const any* x, int64_t& fs) {
    std::set<std::string> gens;
    if (!timeEval(x, fs, nullptr, &gens)) {
      if (tyOrUnknown(x).k == Ty::Time)
        refuse(x,
               "delay that is not static (at 0 it would be a delta cycle, "
               "which SystemVerilog does not count)");
      refuse(x, "delay that is not a time");
    }
    if (fs < 0) refuse(x, "negative delay");
    // Of a generic: its value at each instance of the design too (the
    // parameter of the translation is a longint of femtoseconds).
    if (!gens.empty()) {
      if (fs == 0)
        refuse(x,
               "delay of a generic of 0 (a delta cycle, which "
               "SystemVerilog does not count)");
      std::vector<const module_inst*> insts;
      if (m_module && m_design->TopModules())
        for (const module_inst* t : *m_design->TopModules())
          unitInstances(t, m_module->VpiDefName(), insts);
      for (const module_inst* e : insts) {
        GenericEnv env;
        if (e->Param_assigns())
          for (const param_assign* pa : *e->Param_assigns()) {
            if (pa->Lhs() == nullptr) continue;
            const std::string n = lower(pa->Lhs()->VpiName());
            if (!gens.count(n)) continue;
            int64_t v;
            if (!timeEval(pa->Rhs(), v))
              refuse(x, "delay of a generic whose value at instance " +
                            std::string(e->VpiFullName()) + " is not static");
            env[n] = v;
          }
        int64_t v;
        if (!timeEval(x, v, &env) || v <= 0)
          refuse(x, "delay of a generic that instance " +
                        std::string(e->VpiFullName()) +
                        " makes 0 or negative (at 0, a delta cycle)");
      }
    }
    if (x->UhdmType() == uhdmconstant) return timeLiteral(x);
    return ex(x);
  }

  // A wait statement: wait on s; wait until c; wait for t; wait.
  void wait(const wait_stmt* w, int depth, std::string& out) {
    const any* cond = w->VpiCondition();
    const any* tmo = w->Timeout();
    const bool sens = w->Sensitivities() && !w->Sensitivities()->empty();
    if (tmo && (cond || sens))
      refuse(w, "wait with a timeout and a condition or a sensitivity list");
    ind(out, depth);
    if (tmo) {
      int64_t fs = 0;
      const std::string t = delayOf(tmo, fs);
      // wait for 0 ns: a delta cycle.  SystemVerilog's regions do not
      // count them (a continuous assignment settles in the same region, a
      // concurrent one of VHDL a delta later), so what it reads after may
      // differ.
      if (fs == 0)
        refuse(w,
               "wait for 0 ns (a delta cycle, which SystemVerilog does "
               "not count)");
      out += "#(" + t + ");\n";
      // VHDL updates the signals whose transactions mature at a time
      // before any process resumes at it; a delayed SystemVerilog
      // assignment (`s <= #(t) v`) updates in the NBA region, after the
      // processes that resume in the active one.  So in a design of
      // delayed assignments, a process that resumes at a time waits for
      // that region first: the values it reads are those of VHDL, and the
      // assignments of the other processes resuming at that time, in the
      // region after, are not yet seen, as in VHDL's next delta.
      if (designDelayed()) {
        ind(out, depth);
        out += "vhd2sv_tick <= !vhd2sv_tick;\n";
        ind(out, depth);
        out += "@(vhd2sv_tick);\n";
        m_tick = true;
      }
      return;
    }
    // The signals whose events wake it.
    std::vector<const any*> events;
    if (sens) {
      for (const any* e : *w->Sensitivities()) {
        const ref_obj* r = any_cast<const ref_obj*>(e);
        if (r == nullptr || r->Actual_group() == nullptr ||
            isVariable(r->Actual_group()))
          refuse(e, "wait on an element that is not a signal");
        events.push_back(r->Actual_group());
      }
    } else if (cond) {
      std::set<const any*> rd;
      reads(cond, rd);
      events = inSourceOrder(rd);
    }
    std::string ev;
    for (const any* e : events) ev += (ev.empty() ? "" : " or ") + declName(e);
    if (cond == nullptr) {
      out += sens ? "@(" + ev + ");\n" : "wait (1'b0);\n";
      return;
    }
    if (events.empty()) {
      // No signal wakes it: it waits for ever.
      out += "wait (1'b0);\n";
      return;
    }
    // wait until rising_edge(clk): of a bit, the SystemVerilog edge; of a
    // std_logic, a change from '0' to '1' (not from 'X').
    bool rising = true;
    if (const any* clk = edgeOf(cond, rising); clk && !sens) {
      const typespec* ts = objTs(clk);
      if (bitType(ts)) {
        out += std::string("@(") + (rising ? "posedge " : "negedge ") +
               declName(clk) + ");\n";
        return;
      }
      const std::string n = declName(clk);
      const std::string b = "vhd2sv_wait_" + std::to_string(++m_waits);
      out += "begin : " + b + "\n";
      ind(out, depth + 1);
      out += "logic last;\n";
      ind(out, depth + 1);
      out += "do begin\n";
      ind(out, depth + 2);
      out += "last = " + n + ";\n";
      ind(out, depth + 2);
      out += "@(" + n + ");\n";
      ind(out, depth + 1);
      out += std::string("end while (!(last === 1'b") + (rising ? "0" : "1") +
             " && " + n + " === 1'b" + (rising ? "1" : "0") + "));\n";
      ind(out, depth);
      out += "end\n";
      return;
    }
    // VHDL waits for an event first, then tests the condition.
    out += "do @(" + ev + "); while (!(" + condition(cond) + "));\n";
  }

  // Whether a unit of the design has a delayed signal assignment.
  bool designDelayed() {
    if (m_designDelayed < 0) {
      m_designDelayed = 0;
      auto delayed = [](const any* x) {
        const assignment* a = any_cast<const assignment*>(x);
        if (a == nullptr || a->Waveform_elems() == nullptr) return false;
        return std::any_of(
            a->Waveform_elems()->begin(), a->Waveform_elems()->end(),
            [](const waveform_elem* w) { return w->Time() != nullptr; });
      };
      if (m_design->AllModules())
        for (const module_inst* m : *m_design->AllModules()) {
          if (m->VpiLanguage() != vpiVhdlLanguage) continue;
          if (m->Cont_assigns())
            for (const cont_assign* ca : *m->Cont_assigns())
              if (ca->Delay()) m_designDelayed = 1;
          if (m->Process())
            for (const process_stmt* p : *m->Process()) {
              const any* b = p->Stmt();
              if (const event_control* ec = any_cast<const event_control*>(b))
                b = ec->Stmt();
              if (contains(b, delayed)) m_designDelayed = 1;
            }
        }
    }
    return m_designDelayed == 1;
  }

  // Whether a unit of the design has a process of wait statements.
  bool designTimed() {
    if (m_designTimed < 0) {
      m_designTimed = 0;
      if (m_design->AllModules())
        for (const module_inst* m : *m_design->AllModules())
          if (m->VpiLanguage() == vpiVhdlLanguage) {
            if (m->Process())
              for (const process_stmt* p : *m->Process())
                if (timedProcess(p)) m_designTimed = 1;
            if (m->Cont_assigns())
              for (const cont_assign* ca : *m->Cont_assigns())
                if (ca->Delay()) m_designTimed = 1;
          }
    }
    return m_designTimed == 1;
  }

  // Whether a process of the design reads signals at time 0 where that is
  // seen: one of waits, or one that reports.  VHDL runs every process once
  // at time 0 with the initial values of the signals; a concurrent
  // assignment's new value is an event a delta later (LRM 14.7.5).  In
  // such a design the concurrent statements are the processes they are,
  // of signal assignments (the NBA region), so that the signals they drive
  // keep their initial values until then.
  bool designObserved() {
    if (m_designObserved < 0) {
      m_designObserved = designTimed() ? 1 : 0;
      if (m_design->AllModules())
        for (const module_inst* m : *m_design->AllModules())
          if (m->VpiLanguage() == vpiVhdlLanguage && m->Process())
            for (const process_stmt* p : *m->Process()) {
              const any* b = p->Stmt();
              if (const event_control* ec = any_cast<const event_control*>(b))
                b = ec->Stmt();
              if (hasReport(b)) m_designObserved = 1;
            }
    }
    return m_designObserved == 1;
  }

  // Whether a process has no sensitivity list: it runs until its waits.
  static bool timedProcess(const process_stmt* p) {
    if (p->UhdmType() == uhdminitial) return true;
    const always* al = any_cast<const always*>(p);
    return al && al->VpiAlwaysType() != vpiAlwaysComb &&
           any_cast<const event_control*>(al->Stmt()) == nullptr;
  }

  // Whether a statement may wait.
  bool hasWait(const any* s) {
    std::set<const any*> seen;
    return hasWait(s, seen);
  }
  // (Of the procedures it calls too.)
  bool hasWait(const any* s, std::set<const any*>& seen) {
    return contains(s, [&](const any* x) {
      if (x->UhdmType() == uhdmwait_stmt) return true;
      if (const task_call* t = any_cast<const task_call*>(x))
        if (userSub(t->Task()) && seen.insert(t->Task()).second)
          return hasWait(t->Task()->Stmt(), seen);
      return false;
    });
  }

  // Whether a statement reports: a report, an assertion, a finish.
  bool hasReport(const any* s) {
    return contains(s, [](const any* x) {
      return x->UhdmType() == uhdmsys_func_call ||
             x->UhdmType() == uhdmsys_task_call ||
             x->UhdmType() == uhdmimmediate_assert ||
             x->UhdmType() == uhdmtask_call;
    });
  }

  // Whether a statement holds one of which `pred` holds.
  bool contains(const any* s, const std::function<bool(const any*)>& pred) {
    if (s == nullptr) return false;
    if (pred(s)) return true;
    auto sub = [&](const any* x) { return contains(x, pred); };
    switch (s->UhdmType()) {
      case uhdmbegin:
      case uhdmnamed_begin: {
        const VectorOfany* stmts =
            s->UhdmType() == uhdmbegin
                ? any_cast<const begin*>(s)->Stmts()
                : any_cast<const named_begin*>(s)->Stmts();
        if (stmts)
          for (const any* c : *stmts)
            if (sub(c)) return true;
        return false;
      }
      case uhdmif_stmt:
        return sub(any_cast<const if_stmt*>(s)->VpiStmt());
      case uhdmif_else:
        return sub(any_cast<const if_else*>(s)->VpiStmt()) ||
               sub(any_cast<const if_else*>(s)->VpiElseStmt());
      case uhdmcase_stmt: {
        const case_stmt* c = any_cast<const case_stmt*>(s);
        if (c->Case_items())
          for (const case_item* ci : *c->Case_items())
            if (sub(ci->Stmt())) return true;
        return false;
      }
      case uhdmfor_stmt:
        return sub(any_cast<const for_stmt*>(s)->VpiStmt());
      case uhdmwhile_stmt:
        return sub(any_cast<const while_stmt*>(s)->VpiStmt());
      case uhdmforever_stmt:
        return sub(any_cast<const forever_stmt*>(s)->VpiStmt());
      default:
        return false;
    }
  }

  void process(const process_stmt* p, std::string& out) {
    const always* al = any_cast<const always*>(p);
    const bool timed = timedProcess(p);
    if (al == nullptr && !timed) refuse(p, "process that is not an always");
    // A postponed process runs after the last delta of its time step:
    // SystemVerilog has no such region for a process.
    if (p->VhpiIsPostponedP()) refuse(p, "postponed process");
    const any* body = p->Stmt();
    std::set<const any*> sens;
    bool all = false;
    if (const event_control* ec = any_cast<const event_control*>(body)) {
      std::function<void(const any*)> list = [&](const any* c) {
        if (const operation* o = any_cast<const operation*>(c)) {
          if (o->VpiOpType() == vpiEventOrOp || o->VpiOpType() == vpiListOp) {
            for (const any* x : operands(o)) list(x);
            return;
          }
        }
        if (const ref_obj* r = any_cast<const ref_obj*>(c)) {
          if (r->Actual_group()) {
            sens.insert(r->Actual_group());
            return;
          }
        }
        refuse(ec, "sensitivity list element that is not a signal");
      };
      list(ec->VpiCondition());
      body = ec->Stmt();
    } else if (al && al->VpiAlwaysType() == vpiAlwaysComb) {
      all = true;
    } else if (!timed) {
      refuse(p, "process without a sensitivity list (wait statements)");
    }
    // The declarations of the process.
    // The declarations of the process: its types, constants and variables,
    // in their order.
    std::string decls, hoisted;
    std::vector<std::string> declNames;
    std::vector<Item> procDecls;
    if (const scope* sc = any_cast<const scope*>(body)) {
      std::vector<Item> ds;
      std::set<std::tuple<uint32_t, uint32_t, std::string>> seenTypes;
      if (sc->Typespecs())
        for (const typespec* ts : *sc->Typespecs())
          if (declaredType(ts) &&
              seenTypes
                  .emplace(ts->VpiLineNo(), ts->VpiColumnNo(),
                           std::string(ts->VpiName()))
                  .second) {
            Item i = at(ts);
            i.text = typedefOf(ts);
            i.type = m_moduleTypes.count({ts->VpiLineNo(), ts->VpiColumnNo(),
                                          lower(ts->VpiName())}) != 0;
            ds.push_back(i);
            declNames.push_back(lower(ts->VpiName()));
          }
      auto pas = paramAssigns(sc);
      if (sc->Parameters())
        for (const any* a : *sc->Parameters()) {
          const parameter* prm = any_cast<const parameter*>(a);
          if (prm == nullptr) refuse(a, "declaration in a process");
          Item i = at(prm);
          i.text = paramDecl(prm, pas[prm], true) + ";\n";
          ds.push_back(i);
          declNames.push_back(lower(prm->VpiName()));
        }
      if (sc->Variables())
        for (const variables* v : *sc->Variables()) {
          Item i = at(v);
          i.var = v;
          i.bare = decl(objTs(v), v, declName(v));
          i.init = initializer(v, v->Expr());
          i.text = i.bare + i.init + ";\n";
          ds.push_back(i);
          declNames.push_back(lower(v->VpiName()));
          if (m_unitTypeNames.count(lower(v->VpiName())))
            refuse(v, "variable " + std::string(v->VpiName()) +
                          " named as a type of the unit");
        }
      sortItems(ds);
      // (A type the module's declarations hold is already a module item,
      // put before the process.)
      for (const Item& i : ds) {
        decls += "    " + i.text;
        if (!i.type) hoisted += "  " + i.text;
      }
      procDecls = ds;
    }
    const std::string label =
        body && body->UhdmType() == uhdmnamed_begin && !body->VpiName().empty()
            ? declName(body)
            : "";
    auto openBlock = [&](std::string& o) {
      o += label.empty() && decls.empty() ? " begin\n"
           : label.empty()                ? " begin\n"
                                          : " begin : " + label + "\n";
      o += decls;
    };
    // A process of wait statements: an initial one when it ends with a wait
    // for ever (the model's initial), else an always that runs it again.
    // Its variables keep their values between runs: module variables, as
    // those of a clocked process.  `tail` is the wait of a sensitivity list
    // (LRM 11.3: process (s) is ... wait on s; at its end).
    auto emitTimed = [&](const std::string& tail) {
      for (const std::string& n : declNames)
        if (!m_unitNames.insert(n).second)
          refuse(p, "declaration " + n +
                        " of a process named as another one of the unit");
      out += hoisted;
      decls.clear();
      m_timedUnit = true;
      ProcCtx pc;
      pc.timed = true;
      std::map<const any*, int> assigns;
      std::set<const any*> looped;
      // A process runs once when it is an initial, or when its last
      // statement waits for ever (`wait;` after other waits).
      bool once = p->UhdmType() == uhdminitial;
      if (const begin* b = any_cast<const begin*>(body);
          b && b->Stmts() && !b->Stmts()->empty())
        if (const wait_stmt* w = any_cast<const wait_stmt*>(b->Stmts()->back());
            w && w->VpiCondition() == nullptr && w->Timeout() == nullptr &&
            (w->Sensitivities() == nullptr || w->Sensitivities()->empty()))
          once = true;
      if (once) {
        pc.once = true;
        signalAssigns(body, assigns, looped);
        pc.assigns = &assigns;
        pc.looped = &looped;
      }
      out += p->UhdmType() == uhdminitial ? "  initial" : "  always";
      openBlock(out);
      const VectorOfany* stmts =
          body && body->UhdmType() == uhdmbegin
              ? any_cast<const begin*>(body)->Stmts()
          : body && body->UhdmType() == uhdmnamed_begin
              ? any_cast<const named_begin*>(body)->Stmts()
              : nullptr;
      if (stmts)
        for (const any* c : *stmts) stmt(c, 2, out, pc);
      else if (body)
        stmt(body, 2, out, pc);
      out += tail;
      out += "  end\n";
    };
    if (timed) {
      if (p->UhdmType() != uhdminitial && !hasWait(body))
        refuse(p, "process without a sensitivity list or a wait statement");
      emitTimed("");
      return;
    }
    // Clocked: if edge(clk) then .. end if; or if rst = v then .. elsif
    // edge(clk) then .. end if;
    const any* top = only(body);
    bool rising = true, high = true;
    const any* clk = nullptr;
    const any* rst = nullptr;
    const any* resetBranch = nullptr;
    const any* clockBranch = nullptr;
    if (const if_stmt* is = any_cast<const if_stmt*>(top)) {
      clk = edgeOf(is->VpiCondition(), rising);
      clockBranch = is->VpiStmt();
    } else if (const if_else* ie = any_cast<const if_else*>(top)) {
      rst = resetOf(ie->VpiCondition(), high);
      const if_stmt* el = any_cast<const if_stmt*>(ie->VpiElseStmt());
      if (rst && el) {
        clk = edgeOf(el->VpiCondition(), rising);
        resetBranch = ie->VpiStmt();
        clockBranch = el->VpiStmt();
      }
      if (clk == nullptr) rst = nullptr;
    }
    if (clk) {
      if (!all && !sens.count(clk))
        refuse(p, "clocked process whose sensitivity list lacks its clock");
      if (rst && !all && !sens.count(rst))
        refuse(p, "process whose sensitivity list lacks its reset");
      // Only the clock and the reset wake it: other signals of the list
      // change nothing (the body is the template).
      ProcCtx pc;
      // The declarations of a clocked process are module items just before
      // it: its variables keep their value from one clock edge to the next,
      // which tools read more reliably of a module variable than of one
      // declared in the always_ff's block.
      for (const std::string& n : declNames)
        if (!m_unitNames.insert(n).second)
          refuse(p, "declaration " + n +
                        " of a clocked process named as another one of the "
                        "unit");
      out += hoisted;
      decls.clear();
      out += "  always_ff @(" + std::string(rising ? "posedge " : "negedge ") +
             declName(clk);
      if (rst)
        out += std::string(" or ") + (high ? "posedge " : "negedge ") +
               declName(rst);
      out += ")";
      openBlock(out);
      if (rst) {
        ind(out, 2);
        out += "if (" + declName(rst) + " === 1'b" + (high ? "1" : "0") + ")\n";
        stmt(resetBranch, 3, out, pc);
        ind(out, 2);
        out += "else\n";
        stmt(clockBranch, 3, out, pc);
      } else {
        stmt(clockBranch, 2, out, pc);
      }
      out += "  end\n";
      return;
    }
    // Combinational: every signal it reads is in the list; it reads none it
    // writes (so that `=` is `<=`).
    std::set<const any*> rd, wr;
    stmtSignals(body, rd, wr);
    // One that reports runs as VHDL defines it: once at time 0, then at
    // each event of its list.  An always_comb would run again for the
    // initial values (and tools read it as logic).  So does each one of a
    // design whose processes see the values at time 0 (designObserved).
    if (hasReport(body) || designObserved()) {
      // (A concurrent procedure call may wait: its process is the call,
      // then a wait on its signal inputs, LRM 11.4.)
      if (hasWait(body) && body->UhdmType() != uhdmtask_call)
        refuse(p, "wait statement in a process of a sensitivity list");
      std::string ev;
      for (const any* x : inSourceOrder(all ? rd : sens))
        ev += (ev.empty() ? "" : " or ") + declName(x);
      emitTimed(ev.empty() ? "    wait (1'b0);\n" : "    @(" + ev + ");\n");
      return;
    }
    if (!all)
      for (const any* r : inSourceOrder(rd))
        if (!sens.count(r))
          refuse(p, "process whose sensitivity list lacks " +
                        std::string(declName(r)) +
                        " (it would not be combinational)");
    for (const any* w : inSourceOrder(wr))
      if (rd.count(w))
        refuse(p, "combinational process that reads " + declName(w) +
                      ", a signal it assigns");
    // Its variables: SystemVerilog tools read an always_comb as logic, not
    // as a process that runs at each event, so a variable that keeps its
    // value from one run to the next (that a run may read before writing
    // it) has no form there; the initializer of a static variable is not
    // run at each entry either.  A variable written whole before any read
    // takes no initializer; one never written is set at each entry.
    std::string inits;
    if (!procDecls.empty()) {
      std::set<const any*> vars, early, written;
      Defined def;
      for (const Item& i : procDecls)
        if (i.var) vars.insert(i.var);
      earlyReads(body, vars, def, early);
      varsWritten(body, written);
      decls.clear();
      for (const Item& i : procDecls) {
        if (i.var == nullptr) {
          decls += "    " + i.text;
          continue;
        }
        if (early.count(i.var) && written.count(i.var))
          refuse(i.var, "variable " + declName(i.var) +
                            " of a combinational process that keeps its "
                            "value from one run to the next (it may be read "
                            "before it is written)");
        decls += "    " + i.bare + ";\n";
        if (early.count(i.var) && !i.init.empty())
          inits += "    " + declName(i.var) + i.init + ";\n";
      }
    }
    ProcCtx pc;
    pc.comb = true;
    out += "  always_comb";
    openBlock(out);
    out += inits;
    if (const scope* sc = any_cast<const scope*>(body);
        sc && (body->UhdmType() == uhdmbegin ||
               body->UhdmType() == uhdmnamed_begin)) {
      const VectorOfany* stmts =
          body->UhdmType() == uhdmbegin
              ? any_cast<const begin*>(body)->Stmts()
              : any_cast<const named_begin*>(body)->Stmts();
      (void)sc;
      if (stmts)
        for (const any* c : *stmts) stmt(c, 2, out, pc);
    } else {
      stmt(body, 2, out, pc);
    }
    out += "  end\n";
  }

  // A call of an inlined procedure: a block of its formals and variables,
  // automatic (elaborated at each call), named for each call; a signal
  // formal is its actual.  Its body is a block of its own, that a return
  // leaves, then the outputs are copied to their actuals.
  void inlineCall(const task_call* c, int depth, std::string& out,
                  const ProcCtx& pc) {
    const task_func* tf = c->Task();
    for (const std::string& l : m_returnLabel)
      if (l.find("vhd2sv_" + declName(tf) + "_") == 0)
        refuse(c, "recursive call of procedure " + declName(tf) +
                      " of a signal formal");
    const std::string label =
        "vhd2sv_" + declName(tf) + "_" + std::to_string(++m_inlines);
    std::vector<const io_decl*> formals;
    if (tf->Io_decls())
      for (const io_decl* io : *tf->Io_decls()) formals.push_back(io);
    std::vector<const any*> args;
    if (c->Tf_call_args())
      for (const any* a : *c->Tf_call_args()) args.push_back(a);
    if (args.size() > formals.size())
      refuse(c, "call of more actuals than " + declName(tf) + " has formals");
    // The names and values, in the caller's scope first.
    std::string decls, copyBack;
    std::vector<std::pair<const any*, std::string>> names;
    for (size_t k = 0; k < formals.size(); k++) {
      const io_decl* io = formals[k];
      const any* a = k < args.size() ? args[k] : io->Expr();
      if (a == nullptr)
        refuse(c, "call that omits formal " + declName(io) + ", of no default");
      if (io->VpiObjectClass() == vpiSignalClass) {
        // (A selection of the formal in the body would select the
        // actual's text: of an element or a slice, a scalar formal only.)
        const Ty ft = tyOfTs(objTs(io), io);
        if (a->UhdmType() != uhdmref_obj && a->UhdmType() != uhdmhier_path &&
            (ft.k == Ty::Vec || ft.k == Ty::Arr || ft.k == Ty::Rec ||
             ft.k == Ty::Unknown))
          refuse(a,
                 "signal actual of a composite formal that is not a "
                 "name, of an inlined procedure (not translated yet)");
        names.emplace_back(io,
                           io->VpiDirection() == vpiInput ? ex(a) : lhsText(a));
        m_substActual[io] = a;
        continue;
      }
      const std::string n = label + "_" + std::string(io->VpiName());
      if (io->VpiDirection() == vpiInput) m_formalActual[io] = a;
      Ty t = tyOfTs(objTs(io), io);
      std::string d = decl(objTs(io), io, n);
      if (io->VpiDirection() == vpiOutput) {
        decls += "automatic " + d + ";\n";
      } else {
        decls += "automatic " + d + " = " +
                 (t.k == Ty::Int ? intOperand(a) : ex(a, &t)) + ";\n";
      }
      if (io->VpiDirection() != vpiInput)
        copyBack += lhsText(a) + " = " + n + ";\n";
      names.emplace_back(io, n);
    }
    if (const scope* sc = any_cast<const scope*>(tf)) {
      if (sc->Typespecs() && !sc->Typespecs()->empty())
        refuse(sc->Typespecs()->front(),
               "type declaration of an inlined procedure");
      if (sc->Variables())
        for (const variables* v : *sc->Variables())
          names.emplace_back(v, label + "_" + std::string(v->VpiName()));
    }
    for (const auto& [o, n] : names) m_subst[o] = n;
    struct Reset {
      VhdlToSv::Impl& self;
      const task_func* tf;
      ~Reset() {
        if (tf->Io_decls())
          for (const io_decl* io : *tf->Io_decls()) {
            self.m_subst.erase(io);
            self.m_substActual.erase(io);
            self.m_formalActual.erase(io);
          }
        if (const scope* sc = any_cast<const scope*>(tf); sc && sc->Variables())
          for (const variables* v : *sc->Variables()) self.m_subst.erase(v);
        self.m_returnLabel.pop_back();
      }
    } reset{*this, tf};
    m_returnLabel.push_back(label + "_body");
    if (const scope* sc = any_cast<const scope*>(tf); sc && sc->Variables())
      for (const variables* v : *sc->Variables())
        decls += "automatic " + decl(objTs(v), v, declName(v)) +
                 initializer(v, v->Expr()) + ";\n";
    ind(out, depth);
    out += "begin : " + label + "\n";
    for (size_t p = 0, q; p < decls.size(); p = q + 1) {
      q = decls.find('\n', p);
      ind(out, depth + 1);
      out += decls.substr(p, q - p + 1);
    }
    ind(out, depth + 1);
    out += "begin : " + label + "_body\n";
    const any* body = tf->Stmt();
    const VectorOfany* stmts = body && body->UhdmType() == uhdmbegin
                                   ? any_cast<const begin*>(body)->Stmts()
                                   : nullptr;
    if (stmts)
      for (const any* st : *stmts) stmt(st, depth + 2, out, pc);
    else if (body)
      stmt(body, depth + 2, out, pc);
    ind(out, depth + 1);
    out += "end\n";
    for (size_t p = 0, q; p < copyBack.size(); p = q + 1) {
      q = copyBack.find('\n', p);
      ind(out, depth + 1);
      out += copyBack.substr(p, q - p + 1);
    }
    ind(out, depth);
    out += "end\n";
  }

  // A subprogram: a function of automatic variables (VHDL elaborates the
  // declarations of a subprogram at each call; recursion is then a call),
  // a procedure a task (of a wait or a signal assignment) or a void
  // function.  A variable or constant formal is an input, output or inout:
  // copied in, and out at the return, as VHDL copies a scalar.
  Ty m_retTy;          // of the function being translated
  int m_subDepth = 0;  // of the subprograms being translated
  std::string subprogram(const task_func* tf, const std::string& name = "") {
    const bool isFunc = tf->UhdmType() == uhdmfunction;
    const any* body = tf->Stmt();
    bool assignsSignal = contains(body, [&](const any* x) {
      const assignment* a = any_cast<const assignment*>(x);
      return a && !isVariable(target(a->Lhs()));
    });
    const bool isTask = !isFunc && (hasWait(body) || assignsSignal);
    const Ty saved0 = m_retTy;
    std::string params;
    if (tf->Io_decls())
      for (const io_decl* io : *tf->Io_decls()) {
        const bool sig = io->VpiObjectClass() == vpiSignalClass;
        if (io->VpiObjectClass() == vpiFileClass) refuse(io, "file parameter");
        // A signal formal is the actual itself: of a procedure that waits
        // or drives it, no copy is; a task's ref argument takes no
        // nonblocking assignment (in Verilator).
        (void)sig;  // (a procedure of a signal formal so is inlined)
        if (!params.empty()) params += ", ";
        params += io->VpiDirection() == vpiInput    ? "input "
                  : io->VpiDirection() == vpiOutput ? "output "
                                                    : "inout ";
        params += decl(objTs(io), io, declName(io));
        if (io->Expr()) {
          Ty t = tyOfTs(objTs(io), io);
          params += " = " + ex(io->Expr(), &t);
        }
      }
    std::string out = "  ";
    if (isFunc) {
      const function* fn = any_cast<const function*>(tf);
      const typespec* rts = objTs(fn->Return());
      if (rts == nullptr) refuse(tf, "function whose return type is not known");
      std::string rt = m_specRet.sv.empty() ? svType(rts, tf) : m_specRet.sv;
      if (rt.find(kUnpacked) != std::string::npos)
        refuse(tf, "function of an unpacked array type (not translated yet)");
      out += "function automatic " + rt + " " +
             (name.empty() ? declName(tf) : name);
      m_retTy = m_specRet.sv.empty() ? tyOfTs(rts, tf) : m_specRet.ty;
    } else {
      out += isTask ? "task automatic " : "function automatic void ";
      out += name.empty() ? declName(tf) : name;
      m_retTy = Ty();
    }
    m_subDepth++;
    struct Reset {
      Ty& r;
      Ty saved;
      int& depth;
      ~Reset() {
        r = saved;
        depth--;
      }
    } reset{m_retTy, saved0, m_subDepth};
    out += "(" + params + ");\n";
    if (const scope* sc = any_cast<const scope*>(tf)) {
      if (sc->Typespecs())
        for (const typespec* ts : *sc->Typespecs())
          if (declaredType(ts)) {
            // (A class is no item of a function.)
            if (ptrTs(ts))
              refuse(ts,
                     "access type declared in a subprogram (not "
                     "translated yet)");
            out += "    " + typedefOf(ts);
          }
      auto pas = paramAssigns(sc);
      if (sc->Parameters())
        for (const any* a : *sc->Parameters())
          if (const parameter* prm = any_cast<const parameter*>(a))
            out += "    " + paramDecl(prm, pas[prm], true) + ";\n";
      if (sc->Variables())
        for (const variables* v : *sc->Variables())
          out += "    " + decl(objTs(v), v, declName(v)) +
                 initializer(v, v->Expr()) + ";\n";
    }
    ProcCtx pc;
    pc.timed = true;
    const VectorOfany* stmts = body && body->UhdmType() == uhdmbegin
                                   ? any_cast<const begin*>(body)->Stmts()
                                   : nullptr;
    if (stmts)
      for (const any* c : *stmts) stmt(c, 2, out, pc);
    else if (body)
      stmt(body, 2, out, pc);
    out += isTask ? "  endtask\n" : "  endfunction\n";
    return out;
  }

  // ------------------------------------------------------------ textio
  // std.textio (Surelog #5056): a LINE is a string, a TEXT file the
  // descriptor $fopen gives; WRITE appends the image of a value to the
  // line, WRITELINE writes it and a new line, READLINE reads a line (its
  // end removed), READ takes a value from the front of the line.  The
  // images are nvc's: an integer in decimal, a bit or a vector in bits, a
  // boolean true or false, a real %e (or %.Nf of DIGITS N), a time in the
  // unit given (ns by default) with the digits of a fraction.
  static bool lineTs(const typespec* ts) {
    return ts && ts->UhdmType() == uhdmaccess_typespec &&
           lower(ts->VpiName()) == "line";
  }
  // An access type other than LINE: a class of one member, v, the value
  // designated; an access value a handle of it, null the null handle.
  static bool ptrTs(const typespec* ts) {
    return ts && ts->UhdmType() == uhdmaccess_typespec && !lineTs(ts);
  }
  static const typespec* pointee(const typespec* ts) {
    const access_typespec* a = any_cast<const access_typespec*>(ts);
    return a ? actualTs(a->Elem_typespec()) : nullptr;
  }
  static bool textTs(const typespec* ts) {
    const file_typespec* f = any_cast<const file_typespec*>(ts);
    if (f == nullptr) return false;
    const typespec* e = actualTs(f->Elem_typespec());
    return lower(ts->VpiName()) == "text" ||
           (e && e->UhdmType() == uhdmstring_typespec);
  }

  const any* oneArg(const tf_call* c) {
    if (c->Tf_call_args() == nullptr || c->Tf_call_args()->size() != 1)
      refuse(c, "call of " + std::string(c->VpiName()) + " of no file");
    return c->Tf_call_args()->front();
  }

  // The name an unresolved reference of std.textio names: OUTPUT, INPUT,
  // RIGHT, READ_MODE...
  static std::string predefined(const any* x) {
    const ref_obj* r = any_cast<const ref_obj*>(x);
    if (r == nullptr || r->UhdmType() != uhdmref_obj) return "";
    // A default of std_logic_1164's WRITE, RIGHT of std.textio's SIDE, is
    // resolved to the enumeration literal.
    if (const any* act = r->Actual_group()) {
      if (act->UhdmType() != uhdmenum_const) return "";
      const std::string n = lower(r->VpiName());
      return n == "left" || n == "right" ? n : "";
    }
    return lower(r->VpiName());
  }

  // A file: OUTPUT and INPUT are the standard streams.
  std::string fileArg(const any* x) {
    const std::string p = predefined(x);
    if (p == "output") return "32'h8000_0001";
    if (p == "input") return "32'h8000_0000";
    if (tyOf(x).k != Ty::File) refuse(x, "file that is not a text file");
    return ex(x);
  }

  // The mode of FILE_OPEN: of fopen.
  std::string openMode(const any* x) {
    if (x == nullptr) return "\"r\"";
    const std::string p = predefined(x);
    if (p == "read_mode") return "\"r\"";
    if (p == "write_mode") return "\"w\"";
    if (p == "append_mode") return "\"a\"";
    refuse(x, "file open mode that is not a literal");
  }

  // file f : text open mode is "name": the model's $fopen(name, mode).
  std::string fileOpen(const any* init) {
    const sys_func_call* c = any_cast<const sys_func_call*>(init);
    if (c == nullptr || c->VpiName() != "$fopen" ||
        c->Tf_call_args() == nullptr || c->Tf_call_args()->empty())
      refuse(init, "file of an initial value that is not an open");
    const VectorOfany& a = *c->Tf_call_args();
    m_textio = true;
    return "vhd2sv_fopen(" + strExpr(a[0]) + ", " +
           openMode(a.size() > 1 ? a[1] : nullptr) + ")";
  }

  // A value of type STRING (or a character) as a SystemVerilog string.
  std::string strExpr(const any* x) {
    if (const constant* k = any_cast<const constant*>(x)) {
      if (k->VpiConstType() == vpiStringConst)
        return "string'(" + svString(constString(k)) + ")";
      // A null line: SystemVerilog's empty string.
      if (lower(k->VpiDecompile()) == "null") return "string'(\"\")";
      // (A string literal the model read as a bit string: its text.)
      if (const std::string_view d = k->VpiDecompile();
          d.size() >= 2 && d.front() == '"' && d.back() == '"') {
        std::string body;
        for (size_t i = 1; i + 1 < d.size(); i++) {
          body += d[i];
          if (d[i] == '"') i++;  // "" is one "
        }
        return "string'(" + svString(body) + ")";
      }
      const std::string_view d = k->VpiDecompile();
      if (d.size() == 3 && d.front() == '\'' && d.back() == '\'')
        return "string'(" + svString(std::string(1, d[1])) + ")";
      refuse(x, "string value of a literal that is not a string");
    }
    if (const operation* o = any_cast<const operation*>(x)) {
      std::vector<const any*> v = operands(o);
      // A qualified expression, string'(...), character'(...).
      if (o->VpiOpType() == vpiCastOp && v.size() == 1) return strExpr(v[0]);
      if (o->VpiOpType() == vpiConcatOp) {
        std::string r;
        for (const any* y : v) r += (r.empty() ? "{" : ", ") + strExpr(y);
        return r + "}";
      }
      // l.all, new string'(...).
      if (o->VpiOpType() == vpiVhdlDerefOp || o->VpiOpType() == vpiVhdlNewOp)
        return ex(x);
      refuse(x, "string value of an operation");
    }
    const func_call* f = any_cast<const func_call*>(x);
    const std::string fn = f ? lower(f->VpiName()) : "";
    if (fn == "to_hstring" || fn == "to_ostring") {
      std::string v;
      const std::string fmt = imageFormat(oneArg(f), fn[3], v);
      return "$sformatf(\"" + fmt + "\", " + v + ")";
    }
    if (fn == "to_string" || (x->UhdmType() == uhdmattribute_name &&
                              lower(x->VpiName()) == "image")) {
      std::string v;
      const std::string fmt = imageFormat(x, 's', v);
      return "$sformatf(\"" + fmt + "\", " + v + ")";
    }
    if (tyOf(x).k == Ty::Str) return ex(x);
    refuse(x, "string value of class " + std::string(UhdmName(x->UhdmType())));
  }

  // The image WRITE appends of a value: `just`, `field`, `extra` its
  // JUSTIFIED, FIELD and DIGITS (of a real) or UNIT (of a time).
  std::string writeImage(const any* v, const any* just, const any* field,
                         const any* extra, int digitsOf) {
    std::string img;
    Ty t = tyOf(v);
    // A qualified literal, bit_vector'("1010"): the literal of that type.
    if (const operation* o = any_cast<const operation*>(v);
        o && digitsOf == 0 && o->VpiOpType() == vpiCastOp &&
        operands(o).size() == 1 && operands(o)[0]->UhdmType() == uhdmconstant) {
      const Ty q = tyOfTs(actualTs(o->Typespec()), v);
      if (q.k == Ty::Vec || q.k == Ty::Bit) {
        if (q.numeric)
          refuse(v, "write of a value of unsigned or signed (no textio WRITE)");
        img = bitType(q.ts)
                  ? "$sformatf(\"%b\", " + ex(operands(o)[0], &q) + ")"
                  : upper("%b", ex(operands(o)[0], &q));
      }
    }
    const constant* k = any_cast<const constant*>(v);
    if (k && (lower(k->VpiDecompile()) == "true" ||
              lower(k->VpiDecompile()) == "false"))
      t.k = Ty::Bool;
    bool chr =
        k && k->VpiDecompile().size() == 3 && k->VpiDecompile().front() == '\'';
    if (k && k->VpiConstType() == vpiStringConst) chr = true;
    // An image, TO_STRING, TO_HSTRING: a string.
    if (const func_call* f = any_cast<const func_call*>(v)) {
      const std::string fn = lower(f->VpiName());
      if (fn == "to_string" || fn == "to_hstring" || fn == "to_ostring")
        chr = true;
    }
    if (v->UhdmType() == uhdmattribute_name && lower(v->VpiName()) == "image")
      chr = true;
    if (img.empty() && (digitsOf == 1 || digitsOf == 2)) {
      // HWRITE / OWRITE: the digits of a vector, in upper case (of a
      // BIT_VECTOR, padded with 0 to a whole digit, as %h and %o pad).
      const char* conv = digitsOf == 1 ? "%h" : "%o";
      if (const operation* o = any_cast<const operation*>(v);
          o && o->VpiOpType() == vpiCastOp && operands(o).size() == 1) {
        const Ty q = tyOfTs(actualTs(o->Typespec()), v);
        // (Of an unconstrained BIT_VECTOR mark: the literal's length.)
        if ((q.k != Ty::Vec && q.k != Ty::Bit) || !bitType(q.ts) || q.numeric)
          refuse(v, "hwrite of a value that is not a bit_vector");
        img = upper(conv, ex(operands(o)[0], &q));
      }
    }
    if (!img.empty()) {
      // (Above.)
    } else if (digitsOf == 1 || digitsOf == 2) {
      if (t.k != Ty::Vec) refuse(v, "hwrite of a value that is not a vector");
      std::string val;
      const std::string fmt = imageFormat(v, digitsOf == 1 ? 'h' : 'o', val);
      img = "$sformatf(\"" + fmt + "\", " + val + ")";
    } else if (chr || t.k == Ty::Str || digitsOf == 3) {
      img = strExpr(v);
    } else if (t.k == Ty::Int) {
      img = "$sformatf(\"%0d\", " + intOperand(v) + ")";
    } else if (t.k == Ty::Bool) {
      img = "(" + ex(v) + R"( ? string'("true") : string'("false")))";
    } else if (t.k == Ty::Bit || t.k == Ty::Vec) {
      // Of std_ulogic: x and z as X and Z ('U', 'W' and '-' are x, as in
      // a report).
      if (t.numeric)
        refuse(v, "write of a value of unsigned or signed (no textio WRITE)");
      img = bitType(t.ts) ? "$sformatf(\"%b\", " + ex(v) + ")"
                          : upper("%b", ex(v));
    } else if (t.k == Ty::Real) {
      int64_t d = 0;
      if (extra && !constInt(extra, d))
        refuse(extra, "write of a real of digits that are not a constant");
      img = "$sformatf(\"" +
            (d == 0 ? std::string("%e") : "%." + std::to_string(d) + "f") +
            "\", " + ex(v) + ")";
    } else if (t.k == Ty::Time) {
      int64_t u = 1000000;
      std::string un = "ns";
      if (extra) {
        const constant* uk = any_cast<const constant*>(extra);
        if (uk == nullptr || !timeFs(uk, u) || u <= 0)
          refuse(extra, "write of a time of a unit that is not a literal");
        std::string d(uk->VpiDecompile());
        size_t sp = d.find_last_of(" 0123456789");
        un = lower(d.substr(sp == std::string::npos ? 0 : sp + 1));
      }
      img = "vhd2sv_time(" + ex(v) + ", 64'sd" + std::to_string(u) + ", " +
            svString(un) + ")";
    } else {
      refuse(v, "write of a value of this type (not translated yet)");
    }
    // (Of no field, or of the default 0, the image is not padded.)
    if (field && intOperand(field) != "0") {
      const std::string p = predefined(just);
      if (just && p != "left" && p != "right")
        refuse(just, "write justified by a value that is not a literal");
      img = "vhd2sv_justify(" + img + ", " + (p == "left" ? "1'b0" : "1'b1") +
            ", " + intOperand(field) + ")";
    }
    return img;
  }

  // s(i to j) of a string of a type s(L to R): substr(i - L, j - L) (a
  // SystemVerilog string counts from 0).
  // The left bound of a string object's type (a line's, 1).
  int64_t strLeft(const any* at, const any* a) {
    if (lineTs(objTs(a))) return 1;
    const string_typespec* st = any_cast<const string_typespec*>(objTs(a));
    int64_t lo = 0, hi = 0;
    if (st == nullptr || st->Ranges() == nullptr || st->Ranges()->size() != 1 ||
        !constInt(st->Ranges()->front()->Left_expr(), lo) ||
        !constInt(st->Ranges()->front()->Right_expr(), hi) || lo > hi)
      refuse(at, "index of a string of no ascending range");
    return lo;
  }

  std::string strSlice(const part_select* p, const any* a) {
    const string_typespec* st = any_cast<const string_typespec*>(objTs(a));
    int64_t lo = 0, hi = 0;
    if (st == nullptr || st->Ranges() == nullptr || st->Ranges()->size() != 1 ||
        !constInt(st->Ranges()->front()->Left_expr(), lo) ||
        !constInt(st->Ranges()->front()->Right_expr(), hi) || lo > hi)
      refuse(p, "slice of a string of no ascending range");
    const std::string off = std::to_string(lo);
    return declName(a) + ".substr((" + intOperand(p->Left_range()) + ") - " +
           off + ", (" + intOperand(p->Right_range()) + ") - " + off + ")";
  }

  // A value of type STRING: of an object, a literal, an image.
  bool strValue(const any* x) {
    if (tyOrUnknown(x).k == Ty::Str) return true;
    if (const constant* k = any_cast<const constant*>(x))
      return k->VpiConstType() == vpiStringConst;
    if (x->UhdmType() == uhdmattribute_name)
      return lower(x->VpiName()) == "image";
    if (const func_call* f = any_cast<const func_call*>(x)) {
      const std::string n = lower(f->VpiName());
      return n == "to_string" || n == "to_hstring" || n == "to_ostring";
    }
    return false;
  }

  // The length of a string object's type.
  int64_t strLength(const any* v) {
    const string_typespec* st =
        any_cast<const string_typespec*>(objTs(target(v)));
    int64_t lo = 0, hi = 0;
    if (st == nullptr || st->Ranges() == nullptr || st->Ranges()->size() != 1 ||
        !constInt(st->Ranges()->front()->Left_expr(), lo) ||
        !constInt(st->Ranges()->front()->Right_expr(), hi))
      refuse(v, "read of a string of no known length");
    return (lo > hi ? lo - hi : hi - lo) + 1;
  }

  // A call of a procedure of std.textio; false of another.
  bool textioCall(const task_call* c, int depth, std::string& out) {
    const std::string n = lower(c->VpiName());
    static const std::set<std::string> kProcs = {
        "write",  "writeline", "read",       "readline", "swrite",     "hwrite",
        "owrite", "file_open", "file_close", "flush",    "deallocate", "sread"};
    if (!kProcs.count(n)) return false;
    std::vector<const any*> a;
    if (c->Tf_call_args())
      for (const any* x : *c->Tf_call_args()) a.push_back(x);
    auto arg = [&](size_t i) { return i < a.size() ? a[i] : nullptr; };
    if (a.empty()) refuse(c, "call of " + n + " of no argument");
    ind(out, depth);
    // DEALLOCATE of an access value: the null handle (the object is freed
    // when no handle is left).
    if (n == "deallocate" && a.size() == 1 && tyOrUnknown(a[0]).k == Ty::Ptr) {
      out += lhsText(a[0]) + " = null;\n";
      return true;
    }
    m_textio = true;
    if (n == "file_open") {
      if (a.size() < 2 || a.size() > 4 ||
          (a.size() == 4 || tyOf(a[0]).k != Ty::File))
        refuse(c, "file_open with a status (not translated yet)");
      out += ex(a[0]) + " = vhd2sv_fopen(" + strExpr(a[1]) + ", " +
             openMode(arg(2)) + ");\n";
      return true;
    }
    if (n == "file_close" || n == "flush") {
      out += std::string(n == "flush" ? "$fflush(" : "$fclose(") +
             fileArg(a[0]) + ");\n";
      return true;
    }
    if (n == "deallocate") {
      out += lhsText(a[0]) + " = \"\";\n";
      return true;
    }
    if (n == "writeline" || n == "readline") {
      if (a.size() != 2 || !lineTs(objTs(target(a[1]))))
        refuse(c, n + " of no line");
      const std::string l = lhsText(a[1]);
      if (n == "writeline") {
        const std::string f = fileArg(a[0]);
        out += (f == "32'h8000_0001"
                    ? R"($write("%s\n", )" + l + ");\n"
                    : "$fwrite(" + f + R"(, "%s\n", )" + l + ");\n");
        ind(out, depth);
        out += l + " = \"\";\n";
      } else {
        out += "vhd2sv_readline(" + fileArg(a[0]) + ", " + l + ");\n";
      }
      return true;
    }
    // WRITE(f, string) of a file: the string, no new line.
    if (n == "write" && !lineTs(objTs(target(a[0])))) {
      const std::string f = fileArg(a[0]);
      if (a.size() != 2) refuse(c, "write to a file of more than a value");
      out += (f == "32'h8000_0001"
                  ? "$write(\"%s\", " + strExpr(a[1]) + ");\n"
                  : "$fwrite(" + f + ", \"%s\", " + strExpr(a[1]) + ");\n");
      return true;
    }
    if (!lineTs(objTs(target(a[0])))) refuse(c, n + " of no line");
    const std::string l = lhsText(a[0]);
    if (n == "write" || n == "swrite" || n == "hwrite" || n == "owrite") {
      if (a.size() < 2 || a.size() > 5) refuse(c, n + " of no value");
      out += l + " = {" + l + ", " +
             writeImage(a[1], arg(2), arg(3), arg(4),
                        n == "hwrite"   ? 1
                        : n == "owrite" ? 2
                        : n == "swrite" ? 3
                                        : 0) +
             "};\n";
      return true;
    }
    // SREAD(l, value, strlen): the next word, of at most value'length
    // characters, in the first of value.
    if (n == "sread") {
      if (a.size() != 3 || tyOf(a[1]).k != Ty::Str)
        refuse(c, "sread of no string and length");
      out += "vhd2sv_sread(" + l + ", " + std::to_string(strLength(a[1])) +
             ", " + lhsText(a[1]) + ", " + lhsText(a[2]) + ");\n";
      return true;
    }
    // READ(l, value[, good]).
    if (a.size() < 2 || a.size() > 3) refuse(c, "read of no value");
    const any* v = a[1];
    const Ty t = tyOf(v);
    const std::string dst = lhsText(v);
    const std::string ok = a.size() == 3 ? lhsText(a[2]) : "vhd2sv_ok";
    if (t.k == Ty::Int) {
      out += "vhd2sv_read_int(" + l + ", " + dst + ", " + ok + ");\n";
    } else if (t.k == Ty::Bool) {
      out += "vhd2sv_read_bool(" + l + ", " + dst + ", " + ok + ");\n";
    } else if (t.k == Ty::Real) {
      out += "vhd2sv_read_real(" + l + ", " + dst + ", " + ok + ");\n";
    } else if ((t.k == Ty::Bit || t.k == Ty::Vec) && !t.numeric) {
      if (t.k == Ty::Vec && (!t.hasWidth || !t.w.isConst() || t.w.c > 4096))
        refuse(v, "read of a vector of no known length");
      const int64_t w = t.k == Ty::Bit ? 1 : t.w.c;
      out += dst + " = vhd2sv_read_bits(" + l + ", " + std::to_string(w) +
             ", " + dst + ", " + (bitType(t.ts) ? "1'b0" : "1'b1") + ", " + ok +
             ");\n";
    } else if (t.k == Ty::Str) {
      // Of the length of its type: READ takes that many characters.
      out += "vhd2sv_read_str(" + l + ", " + std::to_string(strLength(v)) +
             ", " + dst + ", " + ok + ");\n";
    } else {
      refuse(v, "read of a value of this type (not translated yet)");
    }
    // Of no GOOD: a read that fails is an error (nvc's).
    if (a.size() == 2) {
      ind(out, depth);
      out +=
          "if (!vhd2sv_ok) $error(\"" + std::string("read failed") + "\");\n";
    }
    return true;
  }

  // (An open of no status that fails is an error of the simulation, LRM
  // 5.5.2: $fopen's 0 a $fatal.)
  static constexpr const char* kTextioFns = R"(  bit vhd2sv_ok;
  function automatic int vhd2sv_fopen(input string name, input string mode);
    int fd = $fopen(name, mode);
    if (fd == 0) $fatal(1, "cannot open file %s", name);
    return fd;
  endfunction
  function automatic void vhd2sv_readline(input int fd, inout string l);
    l = "";
    void'($fgets(l, fd));
    if (l.len() > 0 && l[l.len() - 1] == "\n") l = l.substr(0, l.len() - 2);
  endfunction
  function automatic bit vhd2sv_endfile(input int fd);
    int c = $fgetc(fd);
    if (c == -1) return 1'b1;
    void'($ungetc(c, fd));
    return 1'b0;
  endfunction
  function automatic string vhd2sv_justify(string s, bit right, int field);
    while (s.len() < field) s = right ? {" ", s} : {s, " "};
    return s;
  endfunction
  function automatic string vhd2sv_time(longint v, longint u, string un);
    longint q = v / u;
    longint r = v % u;
    int k = 0;
    string f;
    if (r == 0) return $sformatf("%0d %s", q, un);
    for (longint t = u; t > 1; t = t / 10) k++;
    f = $sformatf("%0d", r < 0 ? -r : r);
    while (f.len() < k) f = {"0", f};
    while (f[f.len() - 1] == "0") f = f.substr(0, f.len() - 2);
    return $sformatf("%s%0d.%s %s", v < 0 && q == 0 ? string'("-") : string'(""), q, f, un);
  endfunction
  function automatic void vhd2sv_skip(inout string l);
    int k = 0;
    while (k < l.len() && (l[k] == " " || l[k] == "\t" || l[k] == 8'ha0)) k++;
    l = l.substr(k, l.len() - 1);
  endfunction
  function automatic void vhd2sv_read_int(inout string l, inout int v, output bit ok);
    int k = 0;
    longint n = 0;
    bit neg = 1'b0;
    vhd2sv_skip(l);
    ok = 1'b0;
    if (k < l.len() && (l[k] == "-" || l[k] == "+")) begin
      neg = l[k] == "-";
      k++;
    end
    while (k < l.len() && ((l[k] >= "0" && l[k] <= "9") || (ok && l[k] == "_"))) begin
      if (l[k] != "_") n = n * 10 + (l[k] - "0");
      ok = 1'b1;
      k++;
    end
    if (!ok) return;
    v = int'(neg ? -n : n);
    l = l.substr(k, l.len() - 1);
  endfunction
  function automatic logic vhd2sv_bit(byte c, bit sl, output bit ok);
    ok = 1'b1;
    if (c == "0" || (sl && c == "L")) return 1'b0;
    if (c == "1" || (sl && c == "H")) return 1'b1;
    if (sl && c == "Z") return 1'bz;
    if (sl && (c == "U" || c == "X" || c == "W" || c == "-")) return 1'bx;
    ok = 1'b0;
    return 1'b0;
  endfunction
  function automatic logic [4095:0] vhd2sv_read_bits(inout string l, input int n, input logic [4095:0] v, input bit sl, output bit ok);
    logic [4095:0] r = '0;
    int k = 0;
    int got = 0;
    bit one;
    logic b;
    vhd2sv_skip(l);
    while (got < n && k < l.len()) begin
      if (got > 0 && l[k] == "_") begin
        k++;
        continue;
      end
      b = vhd2sv_bit(l[k], sl, one);
      if (!one) break;
      r = {r[4094:0], b};
      got++;
      k++;
    end
    ok = got == n;
    if (!ok) return v;
    l = l.substr(k, l.len() - 1);
    return r;
  endfunction
  function automatic void vhd2sv_read_bool(inout string l, inout bit v, output bit ok);
    string w;
    int k = 0;
    vhd2sv_skip(l);
    while (k < l.len() && l[k] != " " && l[k] != "\t") k++;
    w = l.substr(0, k - 1);
    ok = w.tolower() == "true" || w.tolower() == "false";
    if (!ok) return;
    v = w.tolower() == "true";
    l = l.substr(k, l.len() - 1);
  endfunction
  function automatic void vhd2sv_read_real(inout string l, inout real v, output bit ok);
    string w;
    int k = 0;
    vhd2sv_skip(l);
    while (k < l.len() && ((l[k] >= "0" && l[k] <= "9") || l[k] == "." || l[k] == "-" ||
                           l[k] == "+" || l[k] == "e" || l[k] == "E")) k++;
    w = l.substr(0, k - 1);
    ok = k > 0 && $sscanf(w, "%f", v) == 1;
    if (ok) l = l.substr(k, l.len() - 1);
  endfunction
  function automatic void vhd2sv_sread(inout string l, input int n, inout string v, output int len);
    int k = 0;
    vhd2sv_skip(l);
    while (k < n && k < l.len() && l[k] != " " && l[k] != "\t") k++;
    len = k;
    v = k == 0 ? v : v.len() > k ? {l.substr(0, k - 1), v.substr(k, v.len() - 1)} : l.substr(0, k - 1);
    l = l.substr(k, l.len() - 1);
  endfunction
  function automatic void vhd2sv_read_str(inout string l, input int n, inout string v, output bit ok);
    ok = l.len() >= n;
    if (!ok) return;
    v = l.substr(0, n - 1);
    l = l.substr(n, l.len() - 1);
  endfunction
)";

  // --------------------------------------------------------------- units
  // A declared type, as a typedef; then the class of each access type
  // declared before it that designates it (type cell; type ptr is access
  // cell; type cell is record ... next : ptr; end record).
  std::string typedefOf(const typespec* ts) {
    std::string s = typedefBody(ts);
    for (auto it = m_ptrAfter.begin(); it != m_ptrAfter.end();) {
      if (sameTs(it->first, ts)) {
        for (const typespec* a : it->second) s += "  " + ptrClass(a);
        it = m_ptrAfter.erase(it);
      } else {
        ++it;
      }
    }
    return s;
  }

  static bool sameTs(const typespec* a, const typespec* b) {
    return a == b || (a && b && a->VpiLineNo() == b->VpiLineNo() &&
                      a->VpiColumnNo() == b->VpiColumnNo() &&
                      a->VpiFile() == b->VpiFile() &&
                      lower(a->VpiName()) == lower(b->VpiName()));
  }

  // The class of an access type: its value v, and make(x), new T'(x).
  std::string ptrClass(const typespec* ts) {
    const typespec* e = pointee(ts);
    const std::string n = declName(ts);
    if (unconstrainedTs(e) || (e && e->UhdmType() == uhdmstring_typespec &&
                               !any_cast<const string_typespec*>(e)->Ranges()))
      refuse(ts, "access type of an unconstrained array (not translated yet)");
    return "class " + n + ";\n    " + decl(e, ts, "v") +
           ";\n    static function " + n + " make(input " + decl(e, ts, "x") +
           ");\n      " + n +
           " p = new;\n      p.v = x;\n      return p;\n"
           "    endfunction\n    static function " +
           n + " make0();\n      " + n +
           " p = new;\n      return p;\n    endfunction\n"
           "    static function " +
           n + " chk(input " + n +
           " p);\n      if (p == null) $fatal(1, \"null access "
           "dereference\");\n"
           "      return p;\n    endfunction\n  endclass\n";
  }

  // The access type of an allocator of a value of type `e`: the type
  // wanted (of the target), else of the unit's access types, else of those
  // of the units translated before it (a package's), the one that
  // designates it.
  const typespec* ptrFor(const typespec* e, const any* at,
                         const Ty* want = nullptr, bool must = true) {
    if (want && want->k == Ty::Ptr && ptrTs(want->ts) &&
        sameTs(pointee(want->ts), e))
      return want->ts;
    for (const std::vector<const typespec*>* set :
         {&m_ptrTypes, &m_ptrTypesAll}) {
      const typespec* r = nullptr;
      for (const typespec* a : *set)
        if (sameTs(pointee(a), e)) {
          if (r && !sameTs(r, a))
            refuse(at, "allocator of a type two access types designate");
          r = a;
        }
      if (r) return r;
    }
    if (must) refuse(at, "allocator of a type no access type designates");
    return nullptr;
  }

  std::string typedefBody(const typespec* ts) {
    const std::string n = declName(ts);
    switch (ts->UhdmType()) {
      case uhdmaccess_typespec: {
        const typespec* e = pointee(ts);
        if (lineTs(ts) || e == nullptr) break;
        m_ptrTypes.push_back(ts);
        m_ptrTypesAll.push_back(ts);
        // (Of a type declared after it, the class follows that type.)
        if (declaredType(e) && e->VpiFile() == ts->VpiFile() &&
            (e->VpiLineNo() > ts->VpiLineNo() ||
             (e->VpiLineNo() == ts->VpiLineNo() &&
              e->VpiColumnNo() > ts->VpiColumnNo()))) {
          m_ptrAfter.emplace_back(e, std::vector<const typespec*>{ts});
          return "typedef class " + n + ";\n";
        }
        return "typedef class " + n + ";\n  " + ptrClass(ts);
      }
      case uhdmenum_typespec: {
        const enum_typespec* e = any_cast<const enum_typespec*>(ts);
        // Of the fewest bits that hold its positions, as VHDL synthesis
        // encodes it.
        size_t count = e->Enum_consts() ? e->Enum_consts()->size() : 0;
        int w = 1;
        while ((size_t{1} << w) < count) w++;
        std::string s =
            w == 1 ? "typedef enum logic {"
                   : "typedef enum logic [" + std::to_string(w - 1) + ":0] {";
        std::string sep;
        if (e->Enum_consts())
          for (const enum_const* c : *e->Enum_consts()) {
            // (A character literal, 'a': the escaped identifier \'a'.)
            std::string cs = declName(c);
            if (!m_enumLiterals.insert(lower(cs)).second)
              refuse(c, "enumeration literal " + cs +
                            " declared by two types (overloaded)");
            s += sep + cs;
            sep = ", ";
          }
        return s + "} " + n + ";\n";
      }
      case uhdmstruct_typespec: {
        const struct_typespec* st = any_cast<const struct_typespec*>(ts);
        if (st->Members() == nullptr || st->Members()->empty())
          refuse(ts,
                 "record of no element (SystemVerilog has no empty "
                 "structure)");
        std::string s = unpackedRec(st) ? "typedef struct {\n"
                                        : "typedef struct packed {\n";
        if (st->Members())
          for (const typespec_member* m : *st->Members()) {
            s += "    " + decl(actualTs(m->Typespec()), m, declName(m)) + ";\n";
          }
        return s + "  } " + n + ";\n";
      }
      case uhdmarray_typespec:
      case uhdmlogic_typespec:
      case uhdmbit_typespec: {
        // svType names the declared type; write its structure.
        m_declared[ts] = false;
        std::string s = decl(ts, ts, n);
        m_declared[ts] = true;
        return "typedef " + s + ";\n";
      }
      case uhdmint_typespec:
        return "typedef int " + n + ";\n";
      // A floating-point type: a real (a double, VHDL-2008's 64 bits).
      case uhdmreal_typespec:
        return "typedef real " + n + ";\n";
      default:
        break;
    }
    refuse(ts, "type declaration of class " +
                   std::string(UhdmName(ts->UhdmType())));
  }

  // An element of the longest static prefix of a target: a field, or a
  // constant index range (an index is a range of one).
  struct Elem {
    std::string field;
    int64_t lo = 0, hi = 0;
  };

  bool constInt(const any* x, int64_t& v) {
    const constant* c = any_cast<const constant*>(x);
    return c && intValue(c, v);
  }

  // The object a target writes, and the static part of its selection; a
  // selection that is not static stops the prefix there.
  // Whether the target of a concurrent assignment names its element
  // statically.  `s(i) <= v` of a signal index drives the whole of s in VHDL
  // (the longest static prefix), the other elements holding their value.
  bool staticTarget(const any* lhs) {
    if (const bit_select* b = any_cast<const bit_select*>(lhs))
      return isStatic(b->VpiIndex());
    if (const part_select* p = any_cast<const part_select*>(lhs))
      return isStatic(p->Left_range()) && isStatic(p->Right_range());
    if (const hier_path* h = any_cast<const hier_path*>(lhs)) {
      if (h->Path_elems())
        for (const any* e : *h->Path_elems())
          if (!staticTarget(e)) return false;
    }
    return true;
  }

  bool prefixOf(const any* lhs, const any*& sig, std::vector<Elem>& path) {
    if (lhs == nullptr) return false;
    if (const ref_obj* r = any_cast<const ref_obj*>(lhs)) {
      if (lhs->UhdmType() == uhdmref_obj) {
        sig = r->Actual_group();
        return true;
      }
    }
    if (const bit_select* b = any_cast<const bit_select*>(lhs)) {
      sig = b->Actual_group();
      int64_t v;
      if (constInt(b->VpiIndex(), v)) path.push_back({"", v, v});
      return true;
    }
    if (const part_select* p = any_cast<const part_select*>(lhs)) {
      sig = p->Actual_group();
      int64_t l, r;
      if (constInt(p->Left_range(), l) && constInt(p->Right_range(), r))
        path.push_back({"", std::min(l, r), std::max(l, r)});
      return true;
    }
    if (const hier_path* h = any_cast<const hier_path*>(lhs)) {
      if (h->Path_elems() == nullptr || h->Path_elems()->empty()) return false;
      bool first = true;
      for (const any* e : *h->Path_elems()) {
        if (first) {
          if (!prefixOf(e, sig, path)) return false;
          first = false;
          continue;
        }
        path.push_back({lower(e->VpiName()), 0, 0});
        if (const bit_select* b = any_cast<const bit_select*>(e)) {
          int64_t v;
          if (!constInt(b->VpiIndex(), v)) return true;
          path.push_back({"", v, v});
        }
      }
      return true;
    }
    if (const operation* o = any_cast<const operation*>(lhs))
      if (o->VpiOpType() == vpiConcatOp) {
        // Each piece; the caller sees the first's signal only: refuse.
        refuse(lhs, "aggregate as an assignment target");
      }
    return false;
  }

  static bool overlap(const std::vector<Elem>& a, const std::vector<Elem>& b) {
    for (size_t i = 0; i < a.size() && i < b.size(); i++) {
      if (!a[i].field.empty() || !b[i].field.empty()) {
        if (a[i].field != b[i].field) return false;
        continue;
      }
      if (a[i].hi < b[i].lo || b[i].hi < a[i].lo) return false;
      if (!(a[i].lo == b[i].lo && a[i].hi == b[i].hi)) return true;
    }
    return true;  // one is a prefix of the other
  }

  struct Item {
    uint32_t line = 0, col = 0;
    std::string text;
    const variables* var = nullptr;  // a process variable's declaration
    std::string bare, init;          // its declaration and initializer
    bool type = false;  // a type declaration the module already holds
  };

  void sortItems(std::vector<Item>& items) {
    std::stable_sort(
        items.begin(), items.end(), [](const Item& a, const Item& b) {
          return a.line != b.line ? a.line < b.line : a.col < b.col;
        });
  }

  static Item at(const any* o) {
    Item i;
    i.line = o->VpiLineNo();
    i.col = o->VpiColumnNo();
    return i;
  }

  // The item of a use clause `use lib.pkg.item` the model does not hold,
  // from the source; "all" when there is none.
  std::string useItem(const any* u, const any* unit, const std::string& name) {
    if (u->VpiLineNo() == 0) return "all";
    const std::vector<std::string>& ls =
        lines(u->VpiFile().empty() ? unit->VpiFile() : u->VpiFile());
    if (u->VpiLineNo() > ls.size()) return "all";
    const std::string l = lower(ls[u->VpiLineNo() - 1]);
    size_t i = l.find(lower(name), u->VpiColumnNo() ? u->VpiColumnNo() - 1 : 0);
    if (i == std::string::npos) return "all";
    i += name.size();
    while (i < l.size() && l[i] == ' ') i++;
    // `use lib.pkg;`: the name of the package, none of its items.
    if (i < l.size() && (l[i] == ';' || l[i] == ',')) return "";
    if (i >= l.size() || l[i] != '.') return "all";
    for (i++; i < l.size() && l[i] == ' ';) i++;
    size_t j = i;
    while (j < l.size() && idChar(l[j])) j++;
    if (j == i) return "all";
    return l.substr(i, j - i);
  }

  // The names an import of the item `name` of `p` makes visible: its own,
  // and the literals of an enumeration; none when it is not found.
  std::vector<std::string> packageItems(const package* pkg,
                                        const std::string& name) {
    std::vector<std::string> v;
    if (name == "all" || m_design->AllPackages() == nullptr) return v;
    auto last = [](std::string_view n) {
      n = unitName(n);
      if (size_t d = n.rfind('.'); d != std::string_view::npos)
        n = n.substr(d + 1);
      return lower(n);
    };
    // (Of each model of the package: one may hold its declarations.)
    for (const package* p : *m_design->AllPackages()) {
      if (lower(p->VpiName()) != lower(pkg->VpiName())) continue;
      if (p->Typespecs())
        for (const typespec* ts : *p->Typespecs())
          if (declaredType(ts) && last(ts->VpiName()) == name) {
            v.push_back(declName(ts));
            if (const enum_typespec* e = any_cast<const enum_typespec*>(ts))
              if (e->Enum_consts())
                for (const enum_const* c : *e->Enum_consts())
                  v.push_back(declName(c));
            return v;
          }
      if (p->Parameters())
        for (const any* a : *p->Parameters())
          if (last(a->VpiName()) == name) {
            v.push_back(declName(a));
            return v;
          }
    }
    return v;
  }

  // The `use` clauses of a unit, as imports of the work packages.
  std::string imports(const scope* sc) {
    std::string s;
    m_imported.clear();
    m_arith = Arith::None;
    m_unitPackage = any_cast<const package*>(sc)
                        ? lower(unitName(sc->VpiName()))
                        : std::string();
    if (sc->Typespecs() == nullptr) return s;
    for (const typespec* ts : *sc->Typespecs()) {
      const import_typespec* it = any_cast<const import_typespec*>(ts);
      if (it == nullptr) continue;
      std::string n(it->VpiName());  // lib.pkg
      size_t dot = n.find('.');
      std::string lib = dot == std::string::npos ? "work" : n.substr(0, dot);
      std::string pkg = dot == std::string::npos ? n : n.substr(dot + 1);
      if (lib == "ieee" && (lower(pkg) == "std_logic_arith" ||
                            lower(pkg) == "std_logic_unsigned"))
        m_arith = m_arith == Arith::Signed ? Arith::Signed : Arith::Unsigned;
      if (lib == "ieee" && lower(pkg) == "std_logic_signed")
        m_arith = Arith::Signed;
      if (lib == "ieee" || lib == "std") continue;
      // nvc's own packages give values of the simulator.
      if (lower(lib) == "nvc")
        refuse(ts, "use of package " + n + " of the nvc simulator");
      const package* p = findPackage(pkg);
      if (p == nullptr) refuse(ts, "use of package " + n + " not found");
      // Its calls are written out.
      if (isSupportPackage(p)) continue;
      std::string item(it->Item() ? it->Item()->VpiName() : "all");
      // `use lib.pkg.t` makes t visible, and no other name of the package
      // (a signal may be named as one of its constants): t, and the
      // literals of an enumeration t, which the translation names bare.
      std::vector<std::string> items;
      if (item.empty() || item == "all") {
        const std::string u = useItem(it, sc, n);
        // The package's items are named by expanded names (p.t): pkg::t.
        if (u.empty()) continue;
        items = packageItems(p, u);
      }
      if (!items.empty()) {
        for (const std::string& i : items) {
          s += "  import " + declName(p) + "::" + i + ";\n";
          m_imported.insert(lower(unitName(p->VpiName())) + "::" + lower(i));
        }
        continue;
      }
      s += "  import " + declName(p) +
           "::" + (item.empty() || item == "all" ? "*" : item) + ";\n";
      m_imported.insert(
          lower(unitName(p->VpiName())) +
          (item.empty() || item == "all" ? std::string() : "::" + lower(item)));
    }
    return s;
  }

  const package* findPackage(const std::string& name) {
    if (m_design->AllPackages())
      for (const package* p : *m_design->AllPackages())
        if (lower(unitName(p->VpiName())) == lower(name) &&
            p->VpiFile().find("/pkg/ieee/") == std::string_view::npos)
          return p;
    return nullptr;
  }

  // Whether two unit names are one: a basic identifier of any case, an
  // extended one (\foo\, \Foo\: two units) of the same spelling.
  static bool sameName(std::string_view a, std::string_view b) {
    if (a.find('\\') != std::string_view::npos ||
        b.find('\\') != std::string_view::npos)
      return a == b;
    return lower(a) == lower(b);
  }

  const module_inst* findModule(std::string_view defName) {
    if (m_design->AllModules()) {
      // Of its library (lib@name), else by its name.
      for (const module_inst* m : *m_design->AllModules())
        if (sameName(m->VpiDefName(), defName)) return m;
      for (const module_inst* m : *m_design->AllModules())
        if (sameName(unitName(m->VpiDefName()), unitName(defName))) return m;
    }
    return nullptr;
  }

  // A unit of the same name as `m` in another library: SystemVerilog has
  // one name space of modules, where VHDL has one per library.
  void refuseHomonym(const module_inst* m, const any* at) {
    if (m_design->AllModules() == nullptr) return;
    const std::string def(m->VpiDefName());
    const std::string name(unitName(def));
    for (const module_inst* o : *m_design->AllModules()) {
      const std::string od(o->VpiDefName());
      if (!sameName(od, def) && sameName(unitName(od), name))
        refuse(at, std::string("entity ")
                       .append(name)
                       .append(" of two libraries (")
                       .append(def)
                       .append(", ")
                       .append(od)
                       .append("): SystemVerilog modules share one name "
                               "space"));
    }
  }

  // The name of a port or parameter of the unit `m` as `m` spells it.
  std::string formalName(const module_inst* m, std::string_view formal,
                         bool param, const any* at) {
    if (m == nullptr) return escaped(std::string(formal));
    const bool vhdl = m->VpiLanguage() == vpiVhdlLanguage;
    if (param) {
      if (m->Parameters())
        for (const any* p : *m->Parameters())
          if (lower(p->VpiName()) == lower(formal))
            return vhdl ? declName(p) : escaped(std::string(p->VpiName()));
    } else if (m->Ports()) {
      for (const port* p : *m->Ports())
        if (lower(p->VpiName()) == lower(formal))
          return vhdl ? declName(p) : escaped(std::string(p->VpiName()));
    }
    refuse(at, std::string(param ? "generic " : "port ") + std::string(formal) +
                   " not found in " + std::string(unitName(m->VpiDefName())));
  }

  // The elaborated instances of the unit `def`, at and under `e`.
  static void unitInstances(const module_inst* e, std::string_view def,
                            std::vector<const module_inst*>& r) {
    if (e == nullptr) return;
    if (e->VpiDefName() == def) r.push_back(e);
    if (e->Modules())
      for (const module_inst* c : *e->Modules()) unitInstances(c, def, r);
  }

  // The elaborated instances of `rm`: those of its name and unit in an
  // instance of the unit that holds it.
  void elabInstances(const module_inst* e, std::string_view parentDef,
                     const ref_module* rm, std::vector<const module_inst*>& r) {
    if (e == nullptr || e->Modules() == nullptr) return;
    for (const module_inst* c : *e->Modules()) {
      if (e->VpiDefName() == parentDef && c->VpiName() == rm->VpiName() &&
          c->VpiDefName() == rm->VpiDefName())
        r.push_back(c);
      elabInstances(c, parentDef, rm, r);
    }
  }

  // The generics an instance gives a value that its generic map does not:
  // the defaults of the component declaration (default binding takes
  // them, not those of the entity), as the elaboration gives them.
  std::vector<std::pair<std::string, const any*>> componentGenerics(
      const ref_module* rm) {
    std::vector<std::pair<std::string, const any*>> r;
    const module_inst* parent = any_cast<const module_inst*>(rm->VpiParent());
    if (parent == nullptr || m_design->TopModules() == nullptr) return r;
    std::vector<const module_inst*> elab;
    for (const module_inst* t : *m_design->TopModules())
      elabInstances(t, parent->VpiDefName(), rm, elab);
    std::set<std::string> mapped;
    if (rm->Param_assigns())
      for (const param_assign* pa : *rm->Param_assigns())
        if (pa->Lhs()) mapped.insert(lower(pa->Lhs()->VpiName()));
    std::map<std::string, std::string> first;
    bool firstInst = true;
    for (const module_inst* e : elab) {
      std::map<std::string, std::string> vals;
      if (e->Param_assigns())
        for (const param_assign* pa : *e->Param_assigns()) {
          if (!pa->VpiOverriden() || pa->Lhs() == nullptr) continue;
          const std::string n = lower(pa->Lhs()->VpiName());
          if (mapped.count(n)) continue;
          const constant* c = any_cast<const constant*>(pa->Rhs());
          if (c == nullptr)
            refuse(rm, "generic " + n +
                           " of a component declaration default that is "
                           "not a constant");
          vals[n] = std::string(c->VpiValue());
          if (firstInst) r.emplace_back(std::string(pa->Lhs()->VpiName()), c);
        }
      if (!firstInst && vals != first)
        refuse(rm, "instance " + std::string(rm->VpiName()) +
                       " whose generics differ between its elaborated "
                       "instances");
      if (firstInst) first = vals;
      firstInst = false;
    }
    return r;
  }

  std::string instance(const ref_module* rm) {
    const module_inst* def = findModule(rm->VpiDefName());
    if (def == nullptr)
      refuse(rm, "instance of " + std::string(unitName(rm->VpiDefName())) +
                     ", a unit that is not in the design");
    refuseHomonym(def, rm);
    std::string s = "  ";
    s += def->VpiLanguage() == vpiVhdlLanguage
             ? declName(def)
             : escaped(std::string(unitName(def->VpiDefName())));
    auto formalTy = [&](std::string_view name) {
      Ty ft;
      if (def->Parameters())
        for (const any* fp : *def->Parameters())
          if (lower(fp->VpiName()) == lower(name)) ft = tyOfTs(objTs(fp), fp);
      return ft;
    };
    const auto defaults = componentGenerics(rm);
    if ((rm->Param_assigns() && !rm->Param_assigns()->empty()) ||
        !defaults.empty()) {
      s += " #(";
      std::string sep;
      if (rm->Param_assigns())
        for (const param_assign* pa : *rm->Param_assigns()) {
          const any* lhs = pa->Lhs();
          Ty ft = formalTy(lhs->VpiName());
          s += sep + "." + formalName(def, lhs->VpiName(), true, pa) + "(" +
               ex(pa->Rhs(), &ft) + ")";
          sep = ", ";
        }
      for (const auto& [name, value] : defaults) {
        Ty ft = formalTy(name);
        s += sep + "." + formalName(def, name, true, rm) + "(" +
             ex(value, &ft) + ")";
        sep = ", ";
      }
      s += ")";
    }
    s += " " + declName(rm) + " (";
    std::string sep;
    if (rm->Ports())
      for (const port* p : *rm->Ports()) {
        if (p->VpiName().empty()) refuse(rm, "positional port association");
        s += sep + "." + formalName(def, p->VpiName(), false, p) + "(" +
             (p->High_conn() ? lhsText(p->High_conn()) : "") + ")";
        sep = ", ";
      }
    // Outputs left open (`q => open`, or not associated): an empty
    // connection.  An input left so takes its default, as when omitted.
    if (def->Ports())
      for (const port* dp : *def->Ports()) {
        if (dp->VpiDirection() == vpiInput) continue;
        bool connected = false;
        if (rm->Ports())
          for (const port* p : *rm->Ports())
            connected =
                connected || lower(p->VpiName()) == lower(dp->VpiName());
        if (connected) continue;
        s += sep + "." + formalName(def, dp->VpiName(), false, rm) + "()";
        sep = ", ";
      }
    return s + ");\n";
  }

  std::string paramDecl(const parameter* p, const param_assign* pa,
                        bool local) {
    std::string s = local ? "localparam " : "parameter ";
    {
      std::string t = paramType(objTs(p), p);
      size_t u = t.find(kUnpacked);
      s += u == std::string::npos
               ? t + " " + declName(p)
               : t.substr(0, u) + " " + declName(p) + " " + t.substr(u + 1);
    }
    if (pa && pa->Rhs()) {
      // A constant of a signal's value (its initial value, at
      // elaboration) is no SystemVerilog constant.
      std::set<const any*> objs;
      objectsRead(pa->Rhs(), objs);
      if (!objs.empty())
        refuse(p, "constant " + std::string(p->VpiName()) +
                      " whose value reads the signal or variable " +
                      declName(inSourceOrder(objs).front()));
      Ty t = tyOfTs(objTs(p), p);
      s += " = " + ex(pa->Rhs(), &t);
    }
    return s;
  }

  // The signals, ports and variables an expression reads.
  // With `elems`, a bit select of a constant index is an element read
  // (object, index) there, not a read of its object.
  void objectsRead(const any* x, std::set<const any*>& r,
                   std::set<std::pair<const any*, int64_t>>* elems = nullptr) {
    if (x == nullptr) return;
    auto obj = [&](const any* a) {
      if (a && (any_cast<const nets*>(a) || any_cast<const ports*>(a) ||
                any_cast<const variables*>(a)))
        r.insert(a);
    };
    switch (x->UhdmType()) {
      case uhdmref_obj:
        obj(any_cast<const ref_obj*>(x)->Actual_group());
        return;
      case uhdmbit_select: {
        const bit_select* b = any_cast<const bit_select*>(x);
        int64_t i;
        if (elems && b->Actual_group() && constEval(b->VpiIndex(), i))
          elems->emplace(b->Actual_group(), i);
        else
          obj(b->Actual_group());
        objectsRead(b->VpiIndex(), r, elems);
        return;
      }
      case uhdmpart_select: {
        const part_select* p = any_cast<const part_select*>(x);
        obj(p->Actual_group());
        objectsRead(p->Left_range(), r, elems);
        objectsRead(p->Right_range(), r, elems);
        return;
      }
      case uhdmhier_path: {
        const hier_path* h = any_cast<const hier_path*>(x);
        if (h->Path_elems() && !h->Path_elems()->empty())
          objectsRead(h->Path_elems()->front(), r, elems);
        return;
      }
      case uhdmoperation:
        for (const any* o : operands(any_cast<const operation*>(x)))
          objectsRead(o, r, elems);
        return;
      case uhdmtagged_pattern:
        objectsRead(any_cast<const tagged_pattern*>(x)->Pattern(), r, elems);
        return;
      case uhdmfunc_call: {
        const func_call* f = any_cast<const func_call*>(x);
        if (f->Tf_call_args())
          for (const any* a : *f->Tf_call_args()) objectsRead(a, r, elems);
        return;
      }
      default:
        return;
    }
  }

  std::map<const parameter*, const param_assign*> paramAssigns(
      const scope* sc) {
    std::map<const parameter*, const param_assign*> m;
    if (sc->Param_assigns())
      for (const param_assign* pa : *sc->Param_assigns())
        if (const parameter* p = any_cast<const parameter*>(pa->Lhs()))
          m[p] = pa;
    return m;
  }

  std::string package_(const package* p) {
    // The support package: nothing (its calls are written out).
    if (isSupportPackage(p)) return "";
    m_inPackage = true;
    m_module = nullptr;
    m_upper = false;
    m_textio = false;
    m_ptrTypes.clear();
    m_ptrAfter.clear();
    m_rangeFn = false;
    m_specs.clear();
    m_specNames.clear();
    struct Reset {
      bool& b;
      ~Reset() { b = false; }
    } reset{m_inPackage};
    m_enumLiterals.clear();
    m_genericDefaults.clear();
    std::string out = "package " + declName(p) + ";\n";
    out += imports(p);
    std::vector<Item> items;
    auto pas = paramAssigns(p);
    if (p->Parameters())
      for (const any* a : *p->Parameters()) {
        const parameter* prm = any_cast<const parameter*>(a);
        if (prm == nullptr) refuse(a, "package generic");
        if (pas[prm] == nullptr || pas[prm]->Rhs() == nullptr)
          refuse(prm, "deferred constant " + std::string(prm->VpiName()) +
                          " whose value is not known (no package body)");
        Item i = at(prm);
        i.text = "  " + paramDecl(prm, pas[prm], true) + ";\n";
        items.push_back(i);
      }
    std::set<std::tuple<uint32_t, uint32_t, std::string>> seenTypes;
    if (p->Typespecs())
      for (const typespec* ts : *p->Typespecs())
        if (declaredType(ts) && seenTypes
                                    .emplace(ts->VpiLineNo(), ts->VpiColumnNo(),
                                             std::string(ts->VpiName()))
                                    .second) {
          Item i = at(ts);
          i.text = "  " + typedefOf(ts);
          items.push_back(i);
        }
    if (p->Task_funcs())
      for (const task_func* tf : *p->Task_funcs()) {
        if (inlined(tf) || specialized(tf)) continue;
        Item i = at(tf);
        i.text = subprogram(tf);
        items.push_back(i);
      }
    if (p->Variables() && !p->Variables()->empty())
      refuse(p->Variables()->front(), "shared variable");
    // A signal of a package: a variable of the package (a package has no
    // nets), of its initial value.
    if (p->Nets())
      for (const nets* n : *p->Nets()) {
        Item i = at(n);
        i.text = "  " + decl(objTs(n), n, declName(n)) +
                 initializer(n, n->Expr()) + ";\n";
        items.push_back(i);
      }
    if (p->Array_nets() && !p->Array_nets()->empty())
      refuse(p->Array_nets()->front(), "signal of an array type in a package");
    sortItems(items);
    if (m_upper) out += kUpperFn;
    if (m_textio) out += kTextioFns;
    if (m_rangeFn) out += kRangeFn;
    for (const Item& i : items) out += i.text;
    for (const std::string& sp : m_specs) out += sp;
    return out + "endpackage\n";
  }

  std::string module_(const module_inst* m) {
    m_module = m;
    m_enumLiterals.clear();
    m_timedUnit = false;
    m_upper = false;
    m_textio = false;
    m_ptrTypes.clear();
    m_ptrAfter.clear();
    m_rangeFn = false;
    m_specs.clear();
    m_specNames.clear();
    m_moduleTypes.clear();
    m_tick = false;
    // The names a module item of the unit may not take.
    m_unitNames.clear();
    auto names = [&](const auto* v) {
      if (v)
        for (const auto* x : *v) m_unitNames.insert(lower(x->VpiName()));
    };
    names(m->Ports());
    names(m->Nets());
    names(m->Array_nets());
    names(m->Variables());
    names(m->Parameters());
    m_unitTypeNames.clear();
    if (m->Typespecs())
      for (const typespec* ts : *m->Typespecs())
        if (declaredType(ts)) m_unitTypeNames.insert(lower(ts->VpiName()));
    refuseHomonym(m, m);
    std::string out = "module " + declName(m);
    const std::string imp = imports(m);
    if (!imp.empty()) out += "\n" + imp;
    auto pas = paramAssigns(m);
    // Generics, then the architecture's constants.
    std::vector<const parameter*> generics, locals;
    if (m->Parameters())
      for (const any* a : *m->Parameters()) {
        const parameter* p = any_cast<const parameter*>(a);
        if (p == nullptr) refuse(a, "generic type, subprogram or package");
        (p->VpiLocalParam() ? locals : generics).push_back(p);
      }
    if (m->Generic_subprograms() && !m->Generic_subprograms()->empty())
      refuse(m, "generic subprogram");
    m_genericDefaults.clear();
    for (const parameter* g : generics) {
      int64_t v;
      if (pas[g] && constEval(pas[g]->Rhs(), v))
        m_genericDefaults[declName(g)] = v;
    }
    if (!generics.empty()) {
      out += " #(\n";
      for (size_t i = 0; i < generics.size(); i++) {
        out += "  " + paramDecl(generics[i], pas[generics[i]], false);
        out += i + 1 < generics.size() ? ",\n" : "\n";
      }
      out += ")";
    }
    // Ports.
    std::map<std::string, const nets*> netOf;
    if (m->Nets())
      for (const nets* n : *m->Nets()) netOf[std::string(n->VpiName())] = n;
    if (m->Array_nets())
      for (const array_net* n : *m->Array_nets())
        netOf[std::string(n->VpiName())] = n;
    std::set<const any*> portNets;
    // The signals processes write: an output port among them is a variable,
    // which starts at T'left in VHDL.
    // Those of a clocked process start at T'left; an always_comb writes
    // the others at time 0, and a variable it writes takes no initializer
    // of T'left (a second writer, to tools).
    std::set<const any*> procWritten, clockWritten;
    if (m->Process())
      for (const process_stmt* p : *m->Process()) {
        std::set<const any*> rd, wr;
        const any* body = p->Stmt();
        if (const event_control* ec = any_cast<const event_control*>(body))
          body = ec->Stmt();
        stmtSignals(body, rd, wr);
        procWritten.insert(wr.begin(), wr.end());
        // (A process of waits starts at the initial values, as a clocked
        // one.)
        if (clocked(body) || timedProcess(p) || hasReport(body) ||
            designObserved())
          clockWritten.insert(wr.begin(), wr.end());
      }
    // A concurrent assignment of a design whose processes see the values at
    // time 0 is its process: its signal starts at its initial value.
    if (designObserved() && m->Cont_assigns())
      for (const cont_assign* ca : *m->Cont_assigns()) {
        const any* sig = nullptr;
        std::vector<Elem> path;
        if (prefixOf(ca->Lhs(), sig, path) && sig) {
          // (An output port: its signal, by name.)
          const any* n = sig;
          if (any_cast<const port*>(sig))
            if (auto it = netOf.find(std::string(sig->VpiName()));
                it != netOf.end())
              n = it->second;
          procWritten.insert(n);
          clockWritten.insert(n);
        }
      }
    // (A clock generator too.)
    if (m->Cont_assigns())
      for (const cont_assign* ca : *m->Cont_assigns())
        if (const any* sig = selfTimed(ca)) {
          procWritten.insert(sig);
          clockWritten.insert(sig);
        }
    out += " (\n";
    if (m->Ports())
      for (size_t i = 0; i < m->Ports()->size(); i++) {
        const port* p = m->Ports()->at(i);
        if (p->Mode_view()) refuse(p, "port of a mode view");
        std::string dir;
        switch (p->VpiDirection()) {
          case vpiInput:
            dir = "input";
            break;
          case vpiOutput:
            dir = "output";
            break;
          default:
            refuse(p, "port of mode inout or linkage");
        }
        std::string s = "  " + dir + " " + decl(objTs(p), p, declName(p));
        const nets* n = netOf[std::string(p->VpiName())];
        if (n) portNets.insert(n);
        if (n && n->Expr()) {
          if (p->VpiDirection() != vpiInput)
            refuse(p, "output port with an initial value");
          Ty t = tyOfTs(objTs(p), p);
          s += " = " + ex(n->Expr(), &t);
        } else if (n && p->VpiDirection() == vpiOutput &&
                   procWritten.count(n)) {
          s += clockWritten.count(n) ? leftInit(p) : intLeftOf(objTs(p), p);
        }
        out += s + (i + 1 < m->Ports()->size() ? ",\n" : "\n");
      }
    out += ");\n";
    std::vector<Item> items;
    for (const parameter* p : locals) {
      Item i = at(p);
      i.text = "  " + paramDecl(p, pas[p], true) + ";\n";
      items.push_back(i);
    }
    std::set<std::tuple<uint32_t, uint32_t, std::string>> seenTypes;
    // The types, with their item: one a process declares is a module item
    // put just before the process (SystemVerilog declares no type in an
    // always_comb's own scope here); its name must then be unique.
    std::vector<std::pair<size_t, const typespec*>> typeItems;
    std::map<std::string, const typespec*> typeNames;
    if (m->Typespecs())
      for (const typespec* ts : *m->Typespecs())
        if (declaredType(ts) && seenTypes
                                    .emplace(ts->VpiLineNo(), ts->VpiColumnNo(),
                                             std::string(ts->VpiName()))
                                    .second) {
          std::string tn = lower(ts->VpiName());
          if (!typeNames.emplace(tn, ts).second)
            refuse(ts, "type " + std::string(ts->VpiName()) +
                           " declared twice in the unit (in two processes)");
          Item i = at(ts);
          i.text = "  " + typedefOf(ts);
          m_moduleTypes.insert({ts->VpiLineNo(), ts->VpiColumnNo(), tn});
          typeItems.emplace_back(items.size(), ts);
          items.push_back(i);
        }
    // A signal's declaration, and the same without its initial value: a
    // signal a concurrent statement drives has none in SystemVerilog (a
    // continuously assigned variable takes no initializer), the driver's
    // value replaces it in VHDL before time advances.  (In a design whose
    // processes see time 0, designObserved, the statement is a process and
    // the signal keeps it.)
    std::map<const any*, std::pair<size_t, std::string>> netItems;
    auto netItem = [&](const nets* n) {
      Item i = at(n);
      const std::string d = "  " + decl(objTs(n), n, declName(n));
      // (T'left of a signal an always_comb writes: none, but the left of
      // an integer's 32-bit range the model gives.)
      bool noLeft = false;
      if (procWritten.count(n) && !clockWritten.count(n)) {
        const Ty::K k = tyOfTs(objTs(n), n).k;
        noLeft = n->Expr() == nullptr ||
                 (!explicitInit(n) && (k == Ty::Bit || k == Ty::Vec ||
                                       k == Ty::Rec || k == Ty::Arr));
      }
      i.text = d + (noLeft ? std::string() : initializer(n, n->Expr())) + ";\n";
      netItems[n] = {items.size(), d + ";\n"};
      items.push_back(i);
    };
    if (m->Nets())
      for (const nets* n : *m->Nets()) {
        if (portNets.count(n)) continue;
        netItem(n);
      }
    // A signal of an array of a type that is not a vector (integer_vector).
    if (m->Array_nets())
      for (const array_net* n : *m->Array_nets()) {
        if (portNets.count(n)) continue;
        netItem(n);
      }
    if (m->Variables() && !m->Variables()->empty())
      refuse(m->Variables()->front(), "shared variable");
    if (m->Task_funcs())
      for (const task_func* tf : *m->Task_funcs()) {
        if (!userSub(tf) || inlined(tf) || specialized(tf)) continue;
        Item i = at(tf);
        i.text = subprogram(tf);
        items.push_back(i);
      }
    if (m->Gen_scope_arrays() && !m->Gen_scope_arrays()->empty())
      refuse(m->Gen_scope_arrays()->front(),
             "block or generate statement (not supported yet)");
    if (m->Modules() && !m->Modules()->empty())
      refuse(m->Modules()->front(), "elaborated instance in a definition");
    if (m->Assertions() && !m->Assertions()->empty())
      refuse(m->Assertions()->front(), "assertion (not supported yet)");
    // The concurrent statements, and the drivers of each signal: a
    // process must be the only one writing its signals (always_comb /
    // always_ff); continuous assignments and instance outputs may write
    // disjoint parts of one (VHDL: the longest static prefixes).
    struct Driver {
      std::vector<Elem> path;
      bool process = false;
      const any* by = nullptr;
    };
    std::map<const any*, std::vector<Driver>> drivers;
    auto driveSel = [&](const any* lhs, const any* by, bool proc,
                        bool keepInit = false) {
      const any* sig = nullptr;
      std::vector<Elem> path;
      if (!prefixOf(lhs, sig, path)) return;
      if (sig == nullptr || isVariable(sig)) return;
      if (proc) path.clear();
      for (const Driver& d : drivers[sig])
        if (d.process || proc || overlap(d.path, path))
          refuse(by, "signal " + declName(sig) +
                         " driven by two concurrent statements" +
                         (d.process || proc
                              ? " one of which is a process"
                              : " (VHDL resolution has no SystemVerilog "
                                "form)"));
      drivers[sig].push_back({path, proc, by});
      if (!proc && !keepInit)
        if (auto it = netItems.find(sig); it != netItems.end()) {
          // The parts no statement drives keep the initial value in VHDL.
          if (!path.empty() && any_cast<const nets*>(sig)->Expr() &&
              explicitInit(sig))
            refuse(by, "signal " + declName(sig) +
                           " with an initial value, a part of which a "
                           "concurrent statement drives");
          items[it->second.first].text = it->second.second;
        }
    };
    auto drive = [&](const any* sig, const any* by) {
      if (sig == nullptr || isVariable(sig)) return;
      for (const Driver& d : drivers[sig]) {
        (void)d;
        refuse(by, "signal " + declName(sig) +
                       " driven by two concurrent statements one of which "
                       "is a process");
      }
      drivers[sig].push_back({{}, true, by});
    };
    if (m->Process())
      for (const process_stmt* p : *m->Process()) {
        Item i = at(p);
        process(p, i.text);
        std::set<const any*> rd, wr;
        const any* body = p->Stmt();
        if (const event_control* ec = any_cast<const event_control*>(body))
          body = ec->Stmt();
        stmtSignals(body, rd, wr);
        for (const any* w : wr) drive(w, p);
        for (auto& [k, ts] : typeItems) {
          const uint32_t l = ts->VpiLineNo(), c = ts->VpiColumnNo();
          const bool after = l > p->VpiLineNo() ||
                             (l == p->VpiLineNo() && c >= p->VpiColumnNo());
          const bool before =
              l < p->VpiEndLineNo() ||
              (l == p->VpiEndLineNo() && c <= p->VpiEndColumnNo());
          if (after && before) {
            items[k].line = i.line;
            items[k].col = i.col;
          }
        }
        items.push_back(i);
      }
    if (m->Cont_assigns())
      for (const cont_assign* ca : *m->Cont_assigns()) {
        if (ca->Delay()) {
          // (A cont_assign of a delay is a waveform of one element, inertial
          // without a reject time: the model makes any other concurrent
          // waveform its process.)
          const any* sig = selfTimed(ca);
          if (sig == nullptr)
            refuse(ca,
                   "concurrent signal assignment with a delay, of a value "
                   "other than one of its own target (an inertial delay "
                   "may delete a transaction)");
          Item i = at(ca);
          Ty lt = tyOf(ca->Lhs());
          std::string rhs = ex(ca->Rhs(), &lt);
          if (lt.rangedInt && tyOf(ca->Rhs()).k == Ty::Int &&
              !tyOf(ca->Rhs()).rangedInt && lt.hasWidth)
            rhs = sizeCast(lt.w, rhs);
          int64_t fs = 0;
          const std::string d = delayOf(ca->Delay(), fs);
          if (fs == 0)
            refuse(ca, "concurrent signal assignment of a zero delay");
          m_timedUnit = true;
          i.text = "  always begin\n    ";
          i.text += lhsText(ca->Lhs());
          i.text += " <= #(";
          i.text += d;
          i.text += ") ";
          i.text += rhs;
          i.text += ";\n    @(";
          i.text += declName(sig);
          i.text += ");\n  end\n";
          drive(sig, ca);
          items.push_back(i);
          continue;
        }
        if (!staticTarget(ca->Lhs()))
          refuse(ca, "concurrent assignment to an element of a signal index");
        Item i = at(ca);
        Ty lt = tyOf(ca->Lhs());
        std::string rhs = ex(ca->Rhs(), &lt);
        if (lt.rangedInt && tyOf(ca->Rhs()).k == Ty::Int &&
            !tyOf(ca->Rhs()).rangedInt && lt.hasWidth)
          rhs = sizeCast(lt.w, rhs);
        if (designObserved()) {
          // Its process (LRM 11.6): once at time 0, then at each event of
          // the signals it reads; a signal assignment, in the NBA region.
          std::set<const any*> rd;
          reads(ca->Rhs(), rd);
          std::string ev;
          for (const any* x : inSourceOrder(rd))
            ev += (ev.empty() ? "" : " or ") + declName(x);
          std::string a = lhsText(ca->Lhs());
          a += " <= ";
          a += rhs;
          a += ";\n";
          if (ev.empty()) {
            i.text = "  initial ";
            i.text += a;
          } else {
            i.text = "  always begin\n    ";
            i.text += a;
            i.text += "    @(";
            i.text += ev;
            i.text += ");\n  end\n";
          }
          driveSel(ca->Lhs(), ca, false, true);
          items.push_back(i);
          continue;
        }
        i.text = "  assign " + lhsText(ca->Lhs()) + " = " + rhs + ";\n";
        driveSel(ca->Lhs(), ca, false);
        items.push_back(i);
      }
    if (m->Ref_modules())
      for (const ref_module* rm : *m->Ref_modules()) {
        Item i = at(rm);
        i.text = instance(rm);
        const module_inst* def = findModule(rm->VpiDefName());
        if (rm->Ports() && def && def->Ports())
          for (const port* p : *rm->Ports())
            for (const port* dp : *def->Ports())
              if (lower(dp->VpiName()) == lower(p->VpiName()) &&
                  dp->VpiDirection() != vpiInput)
                driveSel(p->High_conn(), rm, false);
        items.push_back(i);
      }
    sortItems(items);
    // The unit of a delay: VHDL's resolution (nvc, GHDL: fs), one for the
    // whole design: of every module when one has a delay.
    if (m_timedUnit || designTimed())
      out += "  timeunit 1fs;\n  timeprecision 1fs;\n";
    if (m_tick) out += "  logic vhd2sv_tick = 1'b0;\n";
    if (m_upper) out += kUpperFn;
    if (m_textio) out += kTextioFns;
    if (m_rangeFn) out += kRangeFn;
    for (const Item& i : items) out += i.text;
    for (const std::string& sp : m_specs) out += sp;
    return out + "endmodule\n";
  }

  // A package instance an entity declares (`package p is new q generic
  // map (n => g)` among its generics or in its declarations): its values
  // are of each instance of the entity, and SystemVerilog has no package
  // local to a module.
  [[noreturn]] void refuseLocalPackage(const package* p, const any* at) {
    std::string n(unitName(p->VpiName()));
    const size_t dot = n.find('.');
    refuse(at, "package instance " + n.substr(dot + 1) +
                   " declared in the unit " + n.substr(0, dot));
  }

  std::string translate(const any* u) {
    if (const package* p = any_cast<const package*>(u)) {
      if (unitName(p->VpiName()).find('.') != std::string_view::npos)
        refuseLocalPackage(p, p);
      return package_(p);
    }
    if (const module_inst* m = any_cast<const module_inst*>(u)) {
      const std::string prefix = lower(m->VpiDefName()) + ".";
      if (m_design->AllPackages())
        for (const package* p : *m_design->AllPackages())
          if (lower(p->VpiFullName()).rfind(prefix, 0) == 0)
            refuseLocalPackage(p, m);
    }
    if (const module_inst* m = any_cast<const module_inst*>(u))
      return module_(m);
    refuse(u, "design unit");
  }

  std::vector<const any*> unitsOf(const std::filesystem::path& file) const {
    std::vector<const any*> v;
    auto same = [&](std::string_view f) {
      std::error_code ec;
      return std::filesystem::weakly_canonical(std::filesystem::path(f), ec) ==
             file;
    };
    if (m_design->AllPackages())
      for (const package* p : *m_design->AllPackages())
        if (same(p->VpiFile())) v.push_back(p);
    if (m_design->AllModules())
      for (const module_inst* m : *m_design->AllModules())
        if (m->VpiLanguage() == vpiVhdlLanguage && same(m->VpiFile()))
          v.push_back(m);
    std::stable_sort(v.begin(), v.end(), [](const any* a, const any* b) {
      return a->VpiLineNo() < b->VpiLineNo();
    });
    return v;
  }

 private:
  const design* m_design;
  std::map<std::string, std::vector<std::string>> m_lines;
  std::unordered_map<const typespec*, bool> m_declared;
  std::set<std::string> m_enumLiterals;
  const any* m_target = nullptr;  // the assignment target being printed
  // The packages the unit imports (pkg, or pkg::item), and its own name
  // when it is a package.
  std::set<std::string> m_imported;
  std::string m_unitPackage;
  std::map<std::string, bool> m_support;
  // The Synopsys packages the unit uses: their comparisons of a vector
  // with an integer convert the integer to the vector's length (+ 1 for
  // an unsigned one), truncating it; a std_logic_vector is signed under
  // std_logic_signed, else unsigned.
  enum class Arith { None, Unsigned, Signed };
  // Whether the unit has a process of wait statements (its delays need a
  // time unit), and the count of the blocks its waits declared.
  bool m_timedUnit = false;
  bool m_inPackage = false;               // translating a package
  const module_inst* m_module = nullptr;  // the module being translated
  bool m_upper = false;                   // the unit declares vhd2sv_upper
  bool m_textio = false;                  // the unit declares kTextioFns
  bool m_rangeFn = false;                 // the unit declares kRangeFn
  // A value of a scalar type T'VAL, T'SUCC... give: an error out of the
  // range of T (LRM 16.2.2).
  static constexpr const char* kRangeFn =
      R"(  function automatic int vhd2sv_in_range(input int v, input int lo, input int hi);
    if (v < lo || v > hi) $fatal(1, "value %0d outside of range %0d to %0d", v, lo, hi);
    return v;
  endfunction
)";
  std::vector<const typespec*> m_ptrTypes;     // the unit's access types
  std::vector<const typespec*> m_ptrTypesAll;  // of the units before too
  // Of a type declared after an access type that designates it: that
  // access type, whose class follows the type.
  std::vector<std::pair<const typespec*, std::vector<const typespec*>>>
      m_ptrAfter;
  // The image of a std_logic value in VHDL's letters: %b's x and z in upper
  // case.
  static constexpr const char* kUpperFn =
      "  function automatic string vhd2sv_upper(string s);\n"
      "    return s.toupper();\n  endfunction\n";
  std::string upper(const std::string& fmt, const std::string& x) {
    m_upper = true;
    return "vhd2sv_upper($sformatf(\"" + fmt + "\", " + x + "))";
  }
  int m_designTimed = -1;     // designTimed(), once known
  int m_designObserved = -1;  // designObserved(), once known
  // The types the module being translated declares as module items.
  std::set<std::tuple<uint32_t, uint32_t, std::string>> m_moduleTypes;
  int m_designDelayed = -1;  // designDelayed(), once known
  bool m_tick = false;       // the unit declares vhd2sv_tick
  int m_waits = 0;
  // The default values of the generics of the unit, by name.
  std::map<std::string, int64_t> m_genericDefaults;
  Arith m_arith = Arith::None;
};

VhdlToSv::VhdlToSv(const design* d) : m_impl(std::make_unique<Impl>(d)) {}
VhdlToSv::~VhdlToSv() = default;

std::vector<const BaseClass*> VhdlToSv::unitsOf(
    const std::filesystem::path& file) const {
  return m_impl->unitsOf(file);
}

std::string VhdlToSv::translate(const BaseClass* unit) {
  // A defect of the translator is a refusal of the unit, never a crash.
  try {
    return m_impl->translate(unit);
  } catch (const Refusal&) {
    throw;
  } catch (const std::exception& e) {
    throw Refusal{unit, std::string("internal error of the translator (") +
                            e.what() + ")"};
  }
}

}  // namespace SURELOG
