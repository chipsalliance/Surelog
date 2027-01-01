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
 * File:   VhdlDeclarationCheck.cpp
 *
 * A name is declared at most once in a VHDL declarative region (LRM 2008
 * 12.3): two declarations of one region that are homographs are an error.
 * Two declarations are homographs unless both are overloadable (a
 * subprogram, an enumeration literal) -- their profiles are not compared
 * here, so two overloadable ones are never reported.
 *
 * A physical unit is taken as overloadable, as nvc takes it.
 *
 * The regions (LRM 12.1): an entity with each of its architectures (in
 * VHDL-2002 an architecture is a region of its own, inside its entity's), a
 * package with its body, a subprogram (its formals and its declarative
 * part), a process, a block (its generics, ports and declarative part), each
 * body of a generate statement (with the parameter of a for-generate), a
 * component, a protected type, a VHDL-2019 sequential block.  The label of a
 * concurrent statement is declared in the region of the statement part it
 * is in.  The label of a sequential statement is not checked: as nvc does,
 * two loops of one process may have the same label.
 *
 * A second declaration that completes the first is not a homograph: the
 * full constant of a deferred constant, the full type of an incomplete type,
 * the body of a protected type, the body of a package declared in a
 * declarative part.
 */

#include <parser/VhdlParser.h>

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "Surelog/Common/PathId.h"
#include "Surelog/ErrorReporting/Error.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/ErrorReporting/Location.h"
#include "Surelog/SourceCompile/SymbolTable.h"
#include "Surelog/SourceCompile/VhdlParseFile.h"

namespace SURELOG {

namespace {

using P = VhdlParser;

// What a second declaration of the same name may be.
enum class Kind : uint8_t {
  Plain,         // not overloadable
  Overloadable,  // subprogram, enumeration literal
  Alias,         // an alias without a signature: of an object or not
};

// The declarations a later one completes instead of repeating.
enum class Role : uint8_t {
  None,
  DeferredConstant,  // completed by a constant
  Constant,
  IncompleteType,  // completed by a type
  Type,
  ProtectedType,  // completed by a protected type body
  ProtectedBody,
  Package,  // completed by a package body
  PackageBody,
};

struct Decl {
  Kind kind = Kind::Plain;
  Role role = Role::None;
  bool completed = false;
  PathId file;
  uint32_t line = 0;
  uint32_t column = 0;
  std::string text;  // as written
};

struct Region {
  std::map<std::string, std::vector<Decl>> decls;
  // The regions of the packages declared in this one's declarative part,
  // which their bodies extend.
  std::map<std::string, std::shared_ptr<const Region>> packages;
};

std::string keyOf(std::string name) {
  if (name.empty() || name[0] != '\\')
    std::transform(name.begin(), name.end(), name.begin(),
                   [](unsigned char c) { return std::tolower(c); });
  return name;
}

class Checker {
 public:
  explicit Checker(ErrorContainer* errors, SymbolTable* symbols)
      : m_errors(errors), m_symbols(symbols) {}

  // How many declarations of the design's files, in any region, have this
  // name (keyOf).
  int declCount(const std::string& key) const {
    auto it = m_declCount.find(key);
    return it == m_declCount.end() ? 0 : it->second;
  }

  // The regions of the entities and packages of a file, kept where none
  // of that name is yet: those an architecture or a package body extends
  // when its entity or package is in a later file (#4849).  Nothing is
  // reported.
  void primaryUnits(VhdlParseFile* f) {
    auto* df = dynamic_cast<P::Design_fileContext*>(f->getTree());
    if (df == nullptr) return;
    m_quiet = true;
    m_file = f->getFileId();
    const std::string lib = keyOf(f->getLibrary());
    for (P::Design_unitContext* du : df->design_unit()) {
      P::Library_unitContext* lu = du->library_unit();
      P::Primary_unitContext* pu = lu ? lu->primary_unit() : nullptr;
      if (pu == nullptr) continue;
      if (P::Entity_declarationContext* e = pu->entity_declaration()) {
        if (e->identifier().empty()) continue;
        const std::string k = lib + "." + keyOf(e->identifier(0)->getText());
        if (m_laterEntities.count(k)) continue;
        entity(m_laterEntities[k], e);
      } else if (P::Package_declarationContext* p = pu->package_declaration()) {
        if (p->identifier().empty()) continue;
        const std::string k = lib + "." + keyOf(p->identifier(0)->getText());
        if (m_laterPackages.count(k)) continue;
        package(m_laterPackages[k], p);
      }
    }
    m_quiet = false;
  }

  void file(VhdlParseFile* f) {
    auto* df = dynamic_cast<P::Design_fileContext*>(f->getTree());
    if (df == nullptr) return;
    m_file = f->getFileId();
    const std::string lib = keyOf(f->getLibrary());
    for (P::Design_unitContext* du : df->design_unit()) {
      P::Library_unitContext* lu = du->library_unit();
      if (lu == nullptr) continue;
      if (P::Primary_unitContext* pu = lu->primary_unit()) {
        if (P::Entity_declarationContext* e = pu->entity_declaration()) {
          Region r;
          entity(r, e);
          if (!e->identifier().empty())
            m_entities[lib + "." + keyOf(e->identifier(0)->getText())] = r;
        } else if (P::Package_declarationContext* p =
                       pu->package_declaration()) {
          Region r;
          package(r, p);
          if (!p->identifier().empty())
            m_packages[lib + "." + keyOf(p->identifier(0)->getText())] = r;
        }
      } else if (P::Secondary_unitContext* su = lu->secondary_unit()) {
        if (P::Architecture_bodyContext* a = su->architecture_body()) {
          // The architecture extends the region of its entity -- except in
          // VHDL-2002, where it is a region of its own, nested in the
          // entity's (as GHDL takes gna/issue542 under --std=02).
          Region r;
          if (P::NameContext* n = a->name(); n && f->getStandard() != 2002) {
            const std::string k = lib + "." + keyOf(n->getText());
            if (auto it = m_entities.find(k); it != m_entities.end())
              r = it->second;
            else if (auto l = m_laterEntities.find(k);
                     l != m_laterEntities.end())
              r = l->second;
          }
          architecture(r, a);
        } else if (P::Package_bodyContext* b = su->package_body()) {
          Region r;
          if (!b->identifier().empty()) {
            const std::string k =
                lib + "." + keyOf(b->identifier(0)->getText());
            if (auto it = m_packages.find(k); it != m_packages.end())
              r = it->second;
            else if (auto l = m_laterPackages.find(k);
                     l != m_laterPackages.end())
              r = l->second;
          }
          packageBody(r, b);
        }
      }
    }
  }

 private:
  ErrorContainer* const m_errors;
  SymbolTable* const m_symbols;
  PathId m_file;
  // The regions of the entities and packages met so far, by library.name:
  // the last one analyzed is the one a secondary unit extends.
  std::map<std::string, Region> m_entities;
  std::map<std::string, Region> m_packages;
  // The first of each name in all the files (primaryUnits).
  std::map<std::string, Region> m_laterEntities;
  std::map<std::string, Region> m_laterPackages;
  bool m_quiet = false;  // primaryUnits: report nothing
  std::map<std::string, int> m_declCount;

  static bool completes(const Decl& first, const Decl& second) {
    if (first.completed) return false;
    switch (first.role) {
      case Role::DeferredConstant:
        return second.role == Role::Constant;
      case Role::IncompleteType:
        return second.role == Role::Type || second.role == Role::ProtectedType;
      case Role::ProtectedType:
        return second.role == Role::ProtectedBody;
      case Role::Package:
        return second.role == Role::PackageBody;
      default:
        return false;
    }
  }

  void declare(Region& r, antlr4::ParserRuleContext* at,
               const std::string& text, Kind kind = Kind::Plain,
               Role role = Role::None) {
    if (at == nullptr || text.empty()) return;
    Decl d;
    d.kind = kind;
    d.role = role;
    d.file = m_file;
    d.text = text;
    if (antlr4::Token* t = at->getStart()) {
      d.line = static_cast<uint32_t>(t->getLine());
      d.column = static_cast<uint32_t>(t->getCharPositionInLine() + 1);
    }
    if (!m_quiet) m_declCount[keyOf(text)]++;
    std::vector<Decl>& same = r.decls[keyOf(text)];
    const Decl* clash = nullptr;
    bool completion = false;
    for (Decl& e : same) {
      if (completes(e, d)) {
        e.completed = true;
        completion = true;
        break;
      }
      // Two overloadable declarations differ by their profiles, which are
      // not compared; an alias without a signature may denote a subprogram.
      if (e.kind != Kind::Plain && d.kind != Kind::Plain) continue;
      if (clash == nullptr) clash = &e;
    }
    if (!completion && clash != nullptr && !m_quiet) {
      Location loc(d.file, d.line, d.column, m_symbols->registerSymbol(text));
      Location prev(clash->file, clash->line, clash->column,
                    m_symbols->registerSymbol(clash->text));
      Error err(ErrorDefinition::COMP_VHDL_DUPLICATE_DECLARATION, loc, prev);
      m_errors->addError(err);
    }
    same.push_back(std::move(d));
  }

  void declare(Region& r, P::IdentifierContext* id, Kind kind = Kind::Plain,
               Role role = Role::None) {
    if (id != nullptr) declare(r, id, id->getText(), kind, role);
  }
  void declare(Region& r, P::Identifier_listContext* ids,
               Role role = Role::None) {
    if (ids == nullptr) return;
    for (P::IdentifierContext* id : ids->identifier())
      declare(r, id, Kind::Plain, role);
  }
  void declare(Region& r, P::DesignatorContext* d, Kind kind) {
    if (d != nullptr) declare(r, d, d->getText(), kind);
  }

  // --- Interface lists -----------------------------------------------------

  void interfaces(Region& r, P::Interface_listContext* l) {
    if (l == nullptr) return;
    for (P::Interface_elementContext* ie : l->interface_element()) {
      P::Interface_declarationContext* d = ie->interface_declaration();
      if (d == nullptr) continue;
      if (P::Interface_object_declarationContext* o =
              d->interface_object_declaration()) {
        if (auto* c = o->interface_constant_declaration())
          declare(r, c->identifier_list());
        else if (auto* s = o->interface_signal_declaration())
          declare(r, s->identifier_list());
        else if (auto* v = o->interface_variable_declaration())
          declare(r, v->identifier_list());
        else if (auto* f = o->interface_file_declaration())
          declare(r, f->identifier_list());
      } else if (auto* t = d->interface_type_declaration()) {
        if (auto* it = t->interface_incomplete_type_declaration())
          declare(r, it->identifier());
      } else if (auto* s = d->interface_subprogram_declaration()) {
        if (auto* spec = s->interface_subprogram_specification()) {
          if (auto* p = spec->interface_procedure_specification())
            declare(r, p->designator(), Kind::Overloadable);
          else if (auto* f = spec->interface_function_specification())
            declare(r, f->designator(), Kind::Overloadable);
        }
      } else if (auto* p = d->interface_package_declaration()) {
        declare(r, p->identifier());
      }
    }
  }
  void generics(Region& r, P::Generic_clauseContext* g) {
    if (g != nullptr && g->generic_list() != nullptr)
      interfaces(r, g->generic_list()->interface_list());
  }
  void ports(Region& r, P::Port_clauseContext* p) {
    if (p != nullptr && p->port_list() != nullptr)
      interfaces(r, p->port_list()->interface_list());
  }

  // --- Design units --------------------------------------------------------

  void entity(Region& r, P::Entity_declarationContext* e) {
    generics(r, e->generic_clause());
    ports(r, e->port_clause());
    for (P::Entity_declarative_itemContext* i : e->entity_declarative_item())
      item(r, i);
    for (P::Entity_statementContext* s : e->entity_statement()) {
      if (P::LabelContext* l = s->label()) declare(r, l->identifier());
      if (P::Process_statementContext* p = s->process_statement()) process(p);
    }
  }

  void architecture(Region& r, P::Architecture_bodyContext* a) {
    for (P::Block_declarative_itemContext* i : a->block_declarative_item())
      item(r, i);
    for (P::Concurrent_statementContext* s : a->concurrent_statement())
      statement(r, s);
  }

  void package(Region& r, P::Package_declarationContext* p) {
    generics(r, p->generic_clause());
    for (P::Package_declarative_itemContext* i : p->package_declarative_item())
      item(r, i);
  }

  void packageBody(Region& r, P::Package_bodyContext* b) {
    for (P::Process_declarative_itemContext* i : b->process_declarative_item())
      item(r, i);
  }

  // --- Declarative items ---------------------------------------------------

  void subprogramSpec(Region& r, P::Subprogram_specificationContext* spec) {
    if (spec == nullptr) return;
    P::Subprogram_headerContext* h = nullptr;
    P::Formal_parameter_listContext* f = nullptr;
    if (auto* p = spec->procedure_specification()) {
      h = p->subprogram_header();
      f = p->formal_parameter_list();
    } else if (auto* fn = spec->function_specification()) {
      h = fn->subprogram_header();
      f = fn->formal_parameter_list();
    }
    if (h != nullptr && h->generic_list() != nullptr)
      interfaces(r, h->generic_list()->interface_list());
    if (f != nullptr) interfaces(r, f->interface_list());
  }

  static P::DesignatorContext* designatorOf(
      P::Subprogram_specificationContext* spec) {
    if (spec == nullptr) return nullptr;
    if (auto* p = spec->procedure_specification()) return p->designator();
    if (auto* f = spec->function_specification()) return f->designator();
    return nullptr;
  }

  void typeDecl(Region& r, P::Type_declarationContext* t) {
    if (auto* inc = t->incomplete_type_declaration()) {
      declare(r, inc->identifier(), Kind::Plain, Role::IncompleteType);
      return;
    }
    P::Full_type_declarationContext* f = t->full_type_declaration();
    if (f == nullptr) return;
    P::Type_definitionContext* def = f->type_definition();
    Role role = Role::Type;
    if (def != nullptr) {
      if (auto* pt = def->protected_type_definition()) {
        if (auto* d = pt->protected_type_declaration()) {
          role = Role::ProtectedType;
          Region inner;
          generics(inner, d->generic_clause());
          for (auto* i : d->protected_type_declarative_item()) {
            if (auto* sd = i->subprogram_declaration()) {
              declare(inner, designatorOf(sd->subprogram_specification()),
                      Kind::Overloadable);
              Region formals;
              subprogramSpec(formals, sd->subprogram_specification());
            } else if (auto* si = i->subprogram_instantiation_declaration()) {
              declare(inner, si->designator(), Kind::Overloadable);
            } else if (auto* pv = i->private_variable_declaration()) {
              if (auto* v = pv->variable_declaration())
                declare(inner, v->identifier_list());
            } else if (auto* al = i->alias_declaration()) {
              alias(inner, al);
            }
          }
        } else if (auto* b = pt->protected_type_body()) {
          role = Role::ProtectedBody;
          Region inner;
          for (auto* i : b->process_declarative_item()) item(inner, i);
        }
      }
    }
    declare(r, f->identifier(), Kind::Plain, role);
    if (def == nullptr) return;
    if (auto* s = def->scalar_type_definition()) {
      if (auto* en = s->enumeration_type_definition()) {
        for (P::Enumeration_literalContext* l : en->enumeration_literal())
          declare(r, l, l->getText(), Kind::Overloadable);
      } else if (auto* ph = s->physical_type_definition()) {
        // A unit is taken as nvc takes it: two physical types may each
        // have an `fs`, and a function may have a unit's name.
        if (auto* pu = ph->primary_unit_declaration())
          declare(r, pu->identifier(), Kind::Overloadable);
        for (auto* su : ph->secondary_unit_declaration())
          declare(r, su->identifier(), Kind::Overloadable);
      }
    }
  }

  void alias(Region& r, P::Alias_declarationContext* a) {
    P::Alias_designatorContext* d = a->alias_designator();
    if (d == nullptr) return;
    // An alias of a subprogram or of an enumeration literal is overloadable:
    // with a signature, or with an operator or a character designator, it
    // is one; with a subtype indication it is an object alias.
    Kind kind = Kind::Alias;
    if (a->signature() != nullptr || d->identifier() == nullptr)
      kind = Kind::Overloadable;
    else if (a->subtype_indication() != nullptr)
      kind = Kind::Plain;
    declare(r, d, d->getText(), kind);
  }

  void item(Region& r, P::Process_or_package_declarative_itemContext* i) {
    if (auto* sd = i->subprogram_declaration()) {
      declare(r, designatorOf(sd->subprogram_specification()),
              Kind::Overloadable);
      Region formals;
      subprogramSpec(formals, sd->subprogram_specification());
    } else if (auto* si = i->subprogram_instantiation_declaration()) {
      declare(r, si->designator(), Kind::Overloadable);
    } else if (auto* pd = i->package_declaration()) {
      Region inner;
      package(inner, pd);
      if (!pd->identifier().empty()) {
        declare(r, pd->identifier(0), Kind::Plain, Role::Package);
        r.packages[keyOf(pd->identifier(0)->getText())] =
            std::make_shared<const Region>(std::move(inner));
      }
    } else if (auto* pi = i->package_instantiation_declaration()) {
      declare(r, pi->identifier());
    } else if (auto* t = i->type_declaration()) {
      typeDecl(r, t);
    } else if (auto* st = i->subtype_declaration()) {
      declare(r, st->identifier());
    } else if (auto* c = i->constant_declaration()) {
      declare(r, c->identifier_list(),
              c->conditional_expression() == nullptr ? Role::DeferredConstant
                                                     : Role::Constant);
    } else if (auto* v = i->variable_declaration()) {
      declare(r, v->identifier_list());
    } else if (auto* f = i->file_declaration()) {
      declare(r, f->identifier_list());
    } else if (auto* a = i->alias_declaration()) {
      alias(r, a);
    } else if (auto* ad = i->attribute_declaration()) {
      declare(r, ad->identifier());
    } else if (auto* gt = i->group_template_declaration()) {
      declare(r, gt->identifier());
    } else if (auto* g = i->group_declaration()) {
      declare(r, g->identifier());
    }
  }

  void item(Region& r, P::Process_declarative_itemContext* i) {
    if (auto* pp = i->process_or_package_declarative_item()) {
      item(r, pp);
    } else if (auto* b = i->subprogram_body()) {
      P::Subprogram_specificationContext* spec = b->subprogram_specification();
      declare(r, designatorOf(spec), Kind::Overloadable);
      Region inner;
      subprogramSpec(inner, spec);
      for (auto* d : b->process_declarative_item()) item(inner, d);
      sequential(b);
    } else if (auto* pb = i->package_body()) {
      if (pb->identifier().empty()) return;
      const std::string key = keyOf(pb->identifier(0)->getText());
      declare(r, pb->identifier(0), Kind::Plain, Role::PackageBody);
      Region inner;
      if (auto it = r.packages.find(key); it != r.packages.end())
        inner = *it->second;
      packageBody(inner, pb);
    }
  }

  void component(Region& r, P::Component_declarationContext* c) {
    if (!c->identifier().empty()) declare(r, c->identifier(0));
    Region inner;
    generics(inner, c->generic_clause());
    ports(inner, c->port_clause());
  }

  void item(Region& r, P::Entity_declarative_itemContext* i) {
    if (auto* s = i->signal_declaration()) {
      declare(r, s->identifier_list());
    } else if (auto* mv = i->mode_view_declaration()) {
      if (!mv->identifier().empty()) declare(r, mv->identifier(0));
    } else if (auto* p = i->process_declarative_item()) {
      item(r, p);
    }
  }

  void item(Region& r, P::Block_declarative_itemContext* i) {
    if (auto* e = i->entity_declarative_item())
      item(r, e);
    else if (auto* c = i->component_declaration())
      component(r, c);
  }

  void item(Region& r, P::Package_declarative_itemContext* i) {
    if (auto* pp = i->process_or_package_declarative_item()) {
      item(r, pp);
    } else if (auto* s = i->signal_declaration()) {
      declare(r, s->identifier_list());
    } else if (auto* c = i->component_declaration()) {
      component(r, c);
    } else if (auto* mv = i->mode_view_declaration()) {
      if (!mv->identifier().empty()) declare(r, mv->identifier(0));
    }
  }

  // --- Statements ----------------------------------------------------------

  void process(P::Process_statementContext* p) {
    Region inner;
    for (auto* d : p->process_declarative_item()) item(inner, d);
    sequential(p);
  }

  // The VHDL-2019 sequential blocks of the statements below `c`, each a
  // region.  (The declarative items of `c` are checked by the caller.)
  void sequential(antlr4::tree::ParseTree* c) {
    for (antlr4::tree::ParseTree* child : c->children) {
      if (dynamic_cast<P::Process_declarative_itemContext*>(child)) continue;
      if (auto* b =
              dynamic_cast<P::Sequential_block_statementContext*>(child)) {
        Region inner;
        for (auto* d : b->process_declarative_item()) item(inner, d);
      }
      sequential(child);
    }
  }

  void generateBody(P::Generate_statement_bodyContext* b,
                    P::Parameter_specificationContext* param = nullptr) {
    Region inner;
    if (param != nullptr) declare(inner, param->identifier());
    if (b == nullptr) return;
    for (auto* i : b->block_declarative_item()) item(inner, i);
    for (auto* s : b->concurrent_statement()) statement(inner, s);
  }

  void statement(Region& r, P::Concurrent_statementContext* s) {
    if (P::LabelContext* l = s->label()) declare(r, l->identifier());
    if (auto* b = s->block_statement()) {
      Region inner;
      if (P::Block_headerContext* h = b->block_header()) {
        generics(inner, h->generic_clause());
        ports(inner, h->port_clause());
      }
      for (auto* i : b->block_declarative_item()) item(inner, i);
      for (auto* c : b->concurrent_statement()) statement(inner, c);
    } else if (auto* g = s->generate_statement()) {
      if (auto* f = g->for_generate_statement()) {
        generateBody(f->generate_statement_body(),
                     f->parameter_specification());
      } else if (auto* i = g->if_generate_statement()) {
        for (auto* b : i->generate_statement_body()) generateBody(b);
      } else if (auto* c = g->case_generate_statement()) {
        for (auto* a : c->case_generate_alternative())
          generateBody(a->generate_statement_body());
      }
    } else if (auto* o = s->concurrent_statement_with_optional_label()) {
      if (auto* p = o->process_statement()) process(p);
    }
  }
};

}  // namespace

// expression ::= condition_operator primary | logical_expression (LRM 2008
// 9.1): `?? primary` is an expression of its own, which no binary operator
// takes as an operand.  nvc rejects `?? falling_edge(clk) and tg` ("unexpected
// and") and `a and ?? b` ("unexpected ??"); `(?? b)` is a primary.  The
// grammar reads an operand as an expression: checked here.
static void checkConditionOperands(VhdlParseFile* f, ErrorContainer* errors,
                                   SymbolTable* symbols) {
  std::vector<antlr4::tree::ParseTree*> todo{f->getTree()};
  while (!todo.empty()) {
    antlr4::tree::ParseTree* t = todo.back();
    todo.pop_back();
    if (t == nullptr) continue;
    if (auto* e = dynamic_cast<P::ExpressionContext*>(t);
        e && e->expression().size() == 2) {
      antlr4::tree::ParseTree* op =
          e->children.size() == 3 ? e->children[1] : nullptr;
      for (P::ExpressionContext* x : e->expression()) {
        if (x->COND_OP() == nullptr) continue;
        antlr4::Token* at = x->getStart();
        const std::string text = op ? op->getText() : std::string();
        Location loc(f->getFileId(), static_cast<uint32_t>(at->getLine()),
                     static_cast<uint32_t>(at->getCharPositionInLine() + 1),
                     symbols->registerSymbol(text));
        Error err(ErrorDefinition::COMP_VHDL_CONDITION_OPERAND, loc);
        errors->addError(err);
      }
    }
    for (antlr4::tree::ParseTree* c : t->children) todo.push_back(c);
  }
}

// A subprogram is not called during elaboration before its body is
// elaborated (LRM 2008 14.4.2.1): nvc rejects `constant c : natural := f;`
// in a package that declares f, whose body the package body elaborates
// later ("subprogram F called before its body has been elaborated", GhdlGna
// bug081).  Reported for a call, in an object, subtype or type declaration
// or an attribute specification of a package or of its body, to a function
// of that package whose body is later (in the body), when the name is sure
// to denote it: no other declaration of the design has that name, it is
// none of STD.STANDARD's, and every package the package and its body use is
// one of the design's.  A call in a subprogram body, and the formal default
// of a subprogram, are not elaborated there, and are not checked.
namespace {

bool standardSubprogram(const std::string& key) {
  static const std::set<std::string> kNames = {"now",
                                               "to_string",
                                               "to_hstring",
                                               "to_ostring",
                                               "to_bstring",
                                               "to_binary_string",
                                               "to_octal_string",
                                               "to_hex_string",
                                               "minimum",
                                               "maximum",
                                               "rising_edge",
                                               "falling_edge",
                                               "deallocate",
                                               "file_open",
                                               "file_close",
                                               "file_rewind",
                                               "file_seek",
                                               "file_tell",
                                               "file_state",
                                               "file_mode",
                                               "file_truncate",
                                               "file_size",
                                               "file_canseek",
                                               "read",
                                               "write",
                                               "endfile",
                                               "flush"};
  return kNames.count(key) != 0;
}

struct UnitFile {
  VhdlParseFile* file = nullptr;
  P::Design_unitContext* unit = nullptr;
};

// The calls to `key` in `t`: a name that is just the identifier, as a
// primary or with its actuals.
void callsIn(antlr4::tree::ParseTree* t, const std::string& key,
             std::vector<P::NameContext*>& out) {
  std::vector<antlr4::tree::ParseTree*> todo{t};
  while (!todo.empty()) {
    antlr4::tree::ParseTree* n = todo.back();
    todo.pop_back();
    if (n == nullptr) continue;
    if (auto* x = dynamic_cast<P::NameContext*>(n);
        x && x->name_literal() && x->name_literal()->identifier() &&
        keyOf(x->name_literal()->identifier()->getText()) == key) {
      antlr4::tree::ParseTree* up = x->parent;
      if (auto* nl = dynamic_cast<P::Numeric_literalContext*>(up);
          nl && nl->DECIMAL_LITERAL() == nullptr &&
          nl->BASED_LITERAL() == nullptr)
        out.push_back(x);
      else if (auto* pn = dynamic_cast<P::NameContext*>(up);
               pn && pn->name() == x && pn->association_list())
        out.push_back(x);
    }
    for (antlr4::tree::ParseTree* c : n->children) todo.push_back(c);
  }
}

// An item whose expressions are evaluated when the region is elaborated.
bool elaborated(P::Process_or_package_declarative_itemContext* q) {
  if (q == nullptr) return false;
  if (P::Type_declarationContext* t = q->type_declaration()) {
    P::Full_type_declarationContext* f = t->full_type_declaration();
    return f && f->type_definition() &&
           f->type_definition()->protected_type_definition() == nullptr;
  }
  return q->constant_declaration() || q->variable_declaration() ||
         q->file_declaration() || q->subtype_declaration() ||
         q->attribute_specification();
}

P::DesignatorContext* designator(P::Subprogram_specificationContext* spec) {
  if (spec == nullptr) return nullptr;
  if (auto* p = spec->procedure_specification()) return p->designator();
  if (auto* f = spec->function_specification()) return f->designator();
  return nullptr;
}

class CallBeforeBody {
 public:
  CallBeforeBody(const std::vector<VhdlParseFile*>& files,
                 const Checker& checker, ErrorContainer* errors,
                 SymbolTable* symbols)
      : m_checker(checker), m_errors(errors), m_symbols(symbols) {
    for (VhdlParseFile* f : files) {
      auto* df = dynamic_cast<P::Design_fileContext*>(f->getTree());
      if (df == nullptr) continue;
      const std::string lib = keyOf(f->getLibrary());
      for (P::Design_unitContext* du : df->design_unit()) {
        P::Library_unitContext* lu = du->library_unit();
        if (lu == nullptr) continue;
        if (P::Primary_unitContext* pu = lu->primary_unit()) {
          if (P::Package_declarationContext* p = pu->package_declaration();
              p && !p->identifier().empty()) {
            const std::string name = keyOf(p->identifier(0)->getText());
            m_packageNames.insert(name);
            std::string key = lib;
            key += ".";
            key += name;
            m_decls.emplace_back(std::move(key), UnitFile{f, du});
          }
        } else if (P::Secondary_unitContext* su = lu->secondary_unit()) {
          if (P::Package_bodyContext* b = su->package_body();
              b && !b->identifier().empty()) {
            std::string key = lib;
            key += ".";
            key += keyOf(b->identifier(0)->getText());
            m_bodies[key] = UnitFile{f, du};
          }
        }
      }
    }
  }

  void run() {
    for (auto& [key, d] : m_decls) {
      auto b = m_bodies.find(key);
      if (b != m_bodies.end()) package(d, b->second);
    }
  }

 private:
  const Checker& m_checker;
  ErrorContainer* const m_errors;
  SymbolTable* const m_symbols;
  std::set<std::string> m_packageNames;
  std::vector<std::pair<std::string, UnitFile>> m_decls;
  std::map<std::string, UnitFile> m_bodies;

  // Each package a use clause names is one of the design's.
  bool designUse(P::Use_clauseContext* u) const {
    for (P::Selected_nameContext* sn : u->selected_name()) {
      if (sn->identifier() == nullptr || sn->suffix().empty()) return false;
      const std::string first = keyOf(sn->identifier()->getText());
      const std::string second = keyOf(sn->suffix(0)->getText());
      if (!m_packageNames.count(second) && !m_packageNames.count(first))
        return false;
    }
    return true;
  }
  bool designContext(P::Context_clauseContext* c) const {
    if (c == nullptr) return true;
    for (P::Context_itemContext* ci : c->context_item()) {
      if (ci->context_reference()) return false;
      if (ci->use_clause() && !designUse(ci->use_clause())) return false;
    }
    return true;
  }

  // The name surely denotes the package's subprogram.
  bool sure(const std::string& key) const {
    return !standardSubprogram(key) && m_checker.declCount(key) == 2;
  }

  void report(VhdlParseFile* f, P::NameContext* at) {
    antlr4::Token* t = at->getStart();
    Location loc(f->getFileId(), static_cast<uint32_t>(t->getLine()),
                 static_cast<uint32_t>(t->getCharPositionInLine() + 1),
                 m_symbols->registerSymbol(at->getText()));
    Error err(ErrorDefinition::COMP_VHDL_CALL_BEFORE_BODY, loc);
    m_errors->addError(err);
  }

  void package(const UnitFile& d, const UnitFile& b) {
    P::Package_declarationContext* pd =
        d.unit->library_unit()->primary_unit()->package_declaration();
    P::Package_bodyContext* pb =
        b.unit->library_unit()->secondary_unit()->package_body();
    if (pd->generic_clause() || !designContext(d.unit->context_clause()) ||
        !designContext(b.unit->context_clause()))
      return;
    std::vector<P::Package_declarative_itemContext*> items =
        pd->package_declarative_item();
    std::vector<P::Process_declarative_itemContext*> bitems =
        pb->process_declarative_item();
    for (auto* it : items)
      if (auto* q = it->process_or_package_declarative_item();
          q && q->use_clause() && !designUse(q->use_clause()))
        return;
    for (auto* it : bitems)
      if (auto* q = it->process_or_package_declarative_item();
          q && q->use_clause() && !designUse(q->use_clause()))
        return;
    // The functions of the package, by name: where declared (in the
    // declaration: -1 in the body), where their body is.
    struct Fn {
      int declItem = -1;  // index in the declaration's items
      int bodyDecl = -1;  // index of a declaration in the body's items
      int bodyItem = -1;  // index of the body in the body's items
      int count = 0;
    };
    std::map<std::string, Fn> fns;
    for (size_t i = 0; i < items.size(); i++)
      if (auto* q = items[i]->process_or_package_declarative_item())
        if (auto* sd = q->subprogram_declaration())
          if (P::DesignatorContext* dn =
                  designator(sd->subprogram_specification())) {
            Fn& fn = fns[keyOf(dn->getText())];
            fn.declItem = static_cast<int>(i);
            fn.count++;
          }
    for (size_t i = 0; i < bitems.size(); i++) {
      if (auto* sb = bitems[i]->subprogram_body()) {
        if (P::DesignatorContext* dn =
                designator(sb->subprogram_specification())) {
          Fn& fn = fns[keyOf(dn->getText())];
          if (fn.bodyItem < 0) fn.bodyItem = static_cast<int>(i);
          fn.count++;
        }
      } else if (auto* q = bitems[i]->process_or_package_declarative_item()) {
        if (auto* sd = q->subprogram_declaration())
          if (P::DesignatorContext* dn =
                  designator(sd->subprogram_specification())) {
            Fn& fn = fns[keyOf(dn->getText())];
            fn.bodyDecl = static_cast<int>(i);
            fn.count++;
          }
      }
    }
    for (auto& [key, fn] : fns) {
      // Declared once, with its body once, and no other declaration.
      if (fn.count != 2 || fn.bodyItem < 0 || !sure(key)) continue;
      std::vector<P::NameContext*> calls;
      if (fn.declItem >= 0) {
        for (size_t i = fn.declItem + 1; i < items.size(); i++) {
          P::Package_declarative_itemContext* it = items[i];
          if (it->signal_declaration() ||
              elaborated(it->process_or_package_declarative_item()))
            callsIn(it, key, calls);
        }
        for (P::NameContext* c : calls) report(d.file, c);
        calls.clear();
      }
      const int from = fn.declItem >= 0 ? 0 : fn.bodyDecl + 1;
      if (fn.declItem < 0 && fn.bodyDecl < 0) continue;
      for (int i = from; i < fn.bodyItem; i++)
        if (elaborated(bitems[i]->process_or_package_declarative_item()))
          callsIn(bitems[i], key, calls);
      for (P::NameContext* c : calls) report(b.file, c);
    }
  }
};

// An object of a protected type declared in the region of the type
// before its protected body (LRM 2008 14.4.2: the body is elaborated
// where it stands): a shared variable in the package declaration of its
// type, or before the body in a package body, architecture, block or
// process.  Only a type mark that is the type's simple name, in the
// region that declares the type (a local declaration hides a homograph a
// use clause makes visible); a generic package is left alone.
class ProtectedBeforeBody {
 public:
  ProtectedBeforeBody(ErrorContainer* errors, SymbolTable* symbols)
      : m_errors(errors), m_symbols(symbols) {}

  void run(const std::vector<VhdlParseFile*>& files) {
    // The protected types of each (non-generic) package declaration, by
    // library and name: those its body must elaborate.
    std::map<std::string, std::set<std::string>> declared;
    for (VhdlParseFile* f : files)
      if (auto* df = dynamic_cast<P::Design_fileContext*>(f->getTree()))
        for (P::Design_unitContext* du : df->design_unit())
          if (P::Library_unitContext* lu = du->library_unit())
            if (P::Primary_unitContext* pu = lu->primary_unit())
              if (P::Package_declarationContext* pd = pu->package_declaration();
                  pd && !pd->identifier().empty() && !pd->generic_clause()) {
                std::set<std::string> pending;
                region(f, pd->children, pending);
                std::string key = keyOf(f->getLibrary());
                key += ".";
                key += keyOf(pd->identifier(0)->getText());
                declared[key] = pending;
              }
    for (VhdlParseFile* f : files) {
      auto* df = dynamic_cast<P::Design_fileContext*>(f->getTree());
      if (df == nullptr) continue;
      for (P::Design_unitContext* du : df->design_unit()) {
        P::Library_unitContext* lu = du->library_unit();
        if (lu == nullptr) continue;
        std::set<std::string> pending;
        if (P::Secondary_unitContext* su = lu->secondary_unit())
          if (P::Package_bodyContext* b = su->package_body();
              b && !b->identifier().empty()) {
            std::string key = keyOf(f->getLibrary());
            key += ".";
            key += keyOf(b->identifier(0)->getText());
            auto d = declared.find(key);
            if (d == declared.end()) continue;  // generic, or not found
            pending = d->second;
          }
        nested(f, lu, pending);
      }
    }
  }

 private:
  ErrorContainer* const m_errors;
  SymbolTable* const m_symbols;

  static P::Process_or_package_declarative_itemContext* item(
      antlr4::tree::ParseTree* t) {
    if (auto* x = dynamic_cast<P::Package_declarative_itemContext*>(t))
      return x->process_or_package_declarative_item();
    if (auto* x = dynamic_cast<P::Process_declarative_itemContext*>(t))
      return x->process_or_package_declarative_item();
    auto* e = dynamic_cast<P::Entity_declarative_itemContext*>(t);
    if (auto* x = dynamic_cast<P::Block_declarative_itemContext*>(t))
      e = x->entity_declarative_item();
    if (e && e->process_declarative_item())
      return e->process_declarative_item()
          ->process_or_package_declarative_item();
    return nullptr;
  }

  static bool declarative(antlr4::tree::ParseTree* t) {
    return dynamic_cast<P::Package_declarative_itemContext*>(t) ||
           dynamic_cast<P::Process_declarative_itemContext*>(t) ||
           dynamic_cast<P::Entity_declarative_itemContext*>(t) ||
           dynamic_cast<P::Block_declarative_itemContext*>(t);
  }

  // The name of a type mark that is a simple name, else "".
  static std::string simpleName(P::Subtype_indicationContext* si) {
    if (si == nullptr || si->resolution_indication() || si->constraint() ||
        si->type_mark() == nullptr)
      return "";
    P::NameContext* n = si->type_mark()->name();
    if (n == nullptr || n->children.size() != 1 || !n->name_literal() ||
        !n->name_literal()->identifier())
      return "";
    return keyOf(n->name_literal()->identifier()->getText());
  }

  // The items of one declarative region, in order.
  void region(VhdlParseFile* f,
              const std::vector<antlr4::tree::ParseTree*>& children,
              std::set<std::string>& pending) {
    for (antlr4::tree::ParseTree* c : children) {
      P::Process_or_package_declarative_itemContext* q = item(c);
      if (q == nullptr) continue;
      if (P::Type_declarationContext* t = q->type_declaration()) {
        P::Full_type_declarationContext* ft = t->full_type_declaration();
        if (ft && ft->identifier() && ft->type_definition())
          if (auto* pt = ft->type_definition()->protected_type_definition()) {
            const std::string name = keyOf(ft->identifier()->getText());
            if (pt->protected_type_body())
              pending.erase(name);
            else
              pending.insert(name);
          }
      } else if (P::Variable_declarationContext* v =
                     q->variable_declaration()) {
        const std::string name = simpleName(v->subtype_indication());
        if (!name.empty() && pending.count(name) && v->identifier_list() &&
            !v->identifier_list()->identifier().empty())
          report(f, v->identifier_list()->identifier(0),
                 v->subtype_indication()->getText());
      }
    }
  }

  // Each declarative region under `t`, from `pending` (what the region
  // already declared: the package declaration of a body) for `t`'s own.
  void nested(VhdlParseFile* f, antlr4::tree::ParseTree* t,
              const std::set<std::string>& pending) {
    std::vector<antlr4::tree::ParseTree*> todo{t};
    while (!todo.empty()) {
      antlr4::tree::ParseTree* n = todo.back();
      todo.pop_back();
      if (n == nullptr) continue;
      if (auto* pd = dynamic_cast<P::Package_declarationContext*>(n);
          pd && pd->generic_clause())
        continue;
      bool items = false;
      for (antlr4::tree::ParseTree* c : n->children)
        if (declarative(c)) items = true;
      if (items) {
        std::set<std::string> own;
        if (dynamic_cast<P::Package_bodyContext*>(n) &&
            dynamic_cast<P::Secondary_unitContext*>(n->parent))
          own = pending;
        // A package declaration of a design unit: run() went through it.
        if (!(dynamic_cast<P::Package_declarationContext*>(n) &&
              dynamic_cast<P::Primary_unitContext*>(n->parent)))
          region(f, n->children, own);
      }
      // The regions nested in its items: subprogram bodies, protected
      // bodies, local packages, processes, blocks.
      for (antlr4::tree::ParseTree* c : n->children) todo.push_back(c);
    }
  }

  void report(VhdlParseFile* f, P::IdentifierContext* at,
              const std::string& type) {
    antlr4::Token* t = at->getStart();
    Location loc(f->getFileId(), static_cast<uint32_t>(t->getLine()),
                 static_cast<uint32_t>(t->getCharPositionInLine() + 1),
                 m_symbols->registerSymbol(type));
    Error err(ErrorDefinition::COMP_VHDL_PROTECTED_BEFORE_BODY, loc);
    m_errors->addError(err);
  }
};

}  // namespace

void VhdlParseFile::checkDeclarations(const std::vector<VhdlParseFile*>& files,
                                      ErrorContainer* errors,
                                      SymbolTable* symbols) {
  Checker checker(errors, symbols);
  for (VhdlParseFile* f : files) checker.primaryUnits(f);
  for (VhdlParseFile* f : files) checker.file(f);
  for (VhdlParseFile* f : files) checkConditionOperands(f, errors, symbols);
  CallBeforeBody(files, checker, errors, symbols).run();
  ProtectedBeforeBody(errors, symbols).run(files);
}

}  // namespace SURELOG
