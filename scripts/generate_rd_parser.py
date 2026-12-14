#!/usr/bin/env python3
# Copyright 2026 Alain Dargelas
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
# http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Generate a recursive-descent parser from an ANTLR4 parser grammar.

The generated parser builds the SAME parse tree as the ANTLR-generated one:
instances of the generated `<Grammar>::<Rule>Context` classes, with the same
children, start/stop tokens and parent links, so every listener runs
unchanged.  It does not use ANTLR's prediction (ALL(*)): each decision is
resolved by

  * LL(1), from FIRST sets and (for an empty path) FOLLOW sets, when the
    alternatives' lookahead sets are disjoint;
  * otherwise by bounded speculation: the candidate alternatives (those whose
    LL(1) set holds the next token) are tried IN ORDER in a recognise-only
    mode, and the first one that parses AND is followed by a token that can
    follow the decision is taken.  Rule invocations are memoised during
    speculation (packrat), so a parse is linear in the input size.

Left-recursive rules are rewritten the way ANTLR rewrites them (primary
alternatives, then a precedence-climbing loop over the binary and suffix
alternatives), which yields ANTLR's tree shape.

The output is deterministic and committed (src/SourceCompile/RdParser/); rerun
this script when the grammar changes:

  scripts/generate_rd_parser.py --grammar grammar/SV3_1aParser.g4 \
      --parser SV3_1aParser --class SvRdParser --start top_level_rule \
      --out-dir src/SourceCompile/RdParser --header-dir \
      include/Surelog/SourceCompile/RdParser
"""

import argparse
import os
import re
import sys

# --------------------------------------------------------------------------
# .g4 reading


def lex_g4(text):
  toks = []
  i, n = 0, len(text)
  while i < n:
    c = text[i]
    if c.isspace():
      i += 1
      continue
    if text.startswith('//', i):
      j = text.find('\n', i)
      i = n if j < 0 else j
      continue
    if text.startswith('/*', i):
      i = text.find('*/', i) + 2
      continue
    if c == '{':
      depth, j = 0, i
      while True:
        if text[j] == '{':
          depth += 1
        elif text[j] == '}':
          depth -= 1
          if depth == 0:
            break
        j += 1
      body = text[i + 1:j]
      j += 1
      if j < n and text[j] == '?':
        toks.append(('PRED', body.strip()))
        j += 1
      else:
        toks.append(('ACTION', body))
      i = j
      continue
    if c == '<':
      j = text.find('>', i)
      toks.append(('OPT', text[i + 1:j].replace(' ', '')))
      i = j + 1
      continue
    if c.isalpha() or c == '_':
      j = i
      while j < n and (text[j].isalnum() or text[j] == '_'):
        j += 1
      toks.append(('ID', text[i:j]))
      i = j
      continue
    if text.startswith('::', i):
      toks.append(('P', '::'))
      i += 2
      continue
    if c in ':|;()?*+#@=,.':
      toks.append(('P', c))
      i += 1
      continue
    raise SystemExit(f'g4: unexpected character {c!r} at offset {i}')
  return toks


class Tok:
  def __init__(self, name):
    self.name = name


class Ref:
  def __init__(self, name):
    self.name = name
    self.prec = None  # precedence argument of a left-recursive call


class Pred:
  def __init__(self, code):
    self.code = code


class Block:
  def __init__(self, alts, kind=''):
    self.alts = alts
    self.kind = kind  # '', '?', '*', '+'


class Alt:
  def __init__(self, elems, label=None, assoc_right=False):
    self.elems = elems
    self.label = label
    self.assoc_right = assoc_right


class Rule:
  def __init__(self, name, alts):
    self.name = name
    self.alts = alts
    self.index = 0
    self.lr = None  # (primary_alts, [(prec, alt)]) for a left-recursive rule


class G4Parser:
  def __init__(self, toks):
    self.t = toks
    self.i = 0

  def peek(self, k=0):
    return self.t[self.i + k] if self.i + k < len(self.t) else ('EOF', '')

  def take(self, kind=None, val=None):
    tok = self.peek()
    if (kind and tok[0] != kind) or (val and tok[1] != val):
      raise SystemExit(f'g4: expected {kind} {val}, got {tok}')
    self.i += 1
    return tok

  def grammar(self):
    rules = []
    while self.peek()[0] != 'EOF':
      tok = self.peek()
      if tok == ('ID', 'parser') and self.peek(1) == ('ID', 'grammar'):
        self.i += 2
        self.take('ID')
        self.take('P', ';')
      elif tok == ('ID', 'options'):
        self.i += 1
        self.take('ACTION')
      elif tok == ('P', '@'):
        self.i += 1
        self.take('ID')
        if self.peek() == ('P', '::'):
          self.i += 1
          self.take('ID')
        self.take('ACTION')
      else:
        name = self.take('ID')[1]
        self.take('P', ':')
        alts = self.alts()
        self.take('P', ';')
        rules.append(Rule(name, alts))
    return rules

  def alts(self):
    alts = [self.alt()]
    while self.peek() == ('P', '|'):
      self.i += 1
      alts.append(self.alt())
    return alts

  def alt(self):
    assoc_right = False
    if self.peek()[0] == 'OPT':
      opt = self.take('OPT')[1]
      if opt != 'assoc=right':
        raise SystemExit(f'g4: unsupported option <{opt}>')
      assoc_right = True
    elems = []
    while True:
      tok = self.peek()
      if tok[0] == 'ID':
        self.i += 1
        atom = Tok(tok[1]) if tok[1][0].isupper() else Ref(tok[1])
      elif tok == ('P', '('):
        self.i += 1
        atom = Block(self.alts())
        self.take('P', ')')
      elif tok[0] == 'PRED':
        self.i += 1
        elems.append(Pred(tok[1]))
        continue
      else:
        break
      suffix = self.peek()
      if suffix[0] == 'P' and suffix[1] in '?*+':
        self.i += 1
        if isinstance(atom, Block) and atom.kind == '':
          atom.kind = suffix[1]
        else:
          atom = Block([Alt([atom])], suffix[1])
      elems.append(atom)
    label = None
    if self.peek() == ('P', '#'):
      self.i += 1
      label = self.take('ID')[1]
    return Alt(elems, label, assoc_right)


# --------------------------------------------------------------------------
# Left recursion (ANTLR's LeftRecursiveRuleAnalyzer)


def is_self(e, name):
  return isinstance(e, Ref) and e.name == name


def set_inner_prec(elems, name):
  for e in elems:
    if isinstance(e, Ref) and e.name == name and e.prec is None:
      e.prec = 0
    elif isinstance(e, Block):
      for a in e.alts:
        set_inner_prec(a.elems, name)


def rewrite_left_recursion(rule):
  if not any(a.elems and is_self(a.elems[0], rule.name) for a in rule.alts):
    return
  n = len(rule.alts)
  primary, binary, suffix = [], [], []
  for i, alt in enumerate(rule.alts, 1):
    if alt.label:
      raise SystemExit(f'{rule.name}: labels on left-recursive rules')
    prec = n - i + 1
    elems = alt.elems
    starts = is_self(elems[0], rule.name)
    ends = len(elems) > 1 and is_self(elems[-1], rule.name)
    if starts and ends:
      body = elems[1:]
      body[-1].prec = prec if alt.assoc_right else prec + 1
      set_inner_prec(body, rule.name)
      binary.append((prec, Alt(body)))
    elif starts:
      body = elems[1:]
      set_inner_prec(body, rule.name)
      suffix.append((prec, Alt(body)))
    else:
      if is_self(elems[-1], rule.name):
        elems[-1].prec = prec
      set_inner_prec(elems, rule.name)
      primary.append(alt)
  # ANTLR's loop: the binary alternatives, then the suffix ones
  rule.lr = (primary, binary + suffix)


# --------------------------------------------------------------------------
# FIRST / nullable / FOLLOW


def g_and(a, b):
  if a is None:
    return b
  if b is None:
    return a
  return f'({a}) && ({b})'


def merge_first(dst, src, guard=None):
  changed = False
  for tok, g in src.items():
    g = g_and(guard, g)
    if tok not in dst:
      dst[tok] = g
      changed = True
    else:
      old = dst[tok]
      if old is None:
        continue
      new = None if g is None else (old if old == g else f'({old}) || ({g})')
      if new != old:
        dst[tok] = new
        changed = True
  return changed


class Analysis:
  def __init__(self, rules):
    self.rules = {r.name: r for r in rules}
    self.first = {r.name: {} for r in rules}
    self.nullable = {r.name: False for r in rules}
    self.nullguard = {r.name: None for r in rules}
    changed = True
    while changed:
      changed = False
      for r in rules:
        f, nl, ng = self.alts_info(rule_alts(r))
        if merge_first(self.first[r.name], f):
          changed = True
        if nl and not self.nullable[r.name]:
          self.nullable[r.name] = True
          self.nullguard[r.name] = ng
          changed = True

  def elem_info(self, e):
    """(first: {tok: guard}, nullable, nullguard)"""
    if isinstance(e, Tok):
      return {e.name: None}, False, None
    if isinstance(e, Ref):
      return self.first[e.name], self.nullable[e.name], self.nullguard[e.name]
    if isinstance(e, Pred):
      return {}, True, e.code
    f, nl, ng = self.alts_info(e.alts)
    if e.kind in ('?', '*'):
      return f, True, None
    return f, nl, ng

  def alts_info(self, alts):
    first, nullable, nullguard = {}, False, None
    for a in alts:
      f, nl, ng = self.seq_info(a.elems)
      merge_first(first, f)
      if nl:
        if not nullable:
          nullguard = ng
        elif nullguard is not None:
          nullguard = None if ng is None else f'({nullguard}) || ({ng})'
        nullable = True
    return first, nullable, nullguard

  def seq_info(self, elems):
    first, guard = {}, None
    for e in elems:
      if isinstance(e, Pred):
        guard = g_and(guard, e.code)
        continue
      f, nl, ng = self.elem_info(e)
      merge_first(first, f, guard)
      if not nl:
        return first, False, None
      guard = g_and(guard, ng)
    return first, True, guard


def rule_alts(r):
  """The alternatives of a rule as a single sequence for the analysis."""
  if r.lr:
    primary, loop = r.lr
    return [Alt([Block(primary), Block([a for _, a in loop], '*')])]
  return r.alts


# --------------------------------------------------------------------------
# Code generation


def ctx_class(name):
  return name[0].upper() + name[1:] + 'Context'


def rule_const(name):
  return 'Rule' + name[0].upper() + name[1:]


class Gen:
  def __init__(self, rules, parser, cls, start, ana):
    self.rules = rules
    self.rmap = {r.name: r for r in rules}
    self.P = parser
    self.C = cls
    self.start = start
    self.A = ana
    self.sets = {}      # frozenset -> id
    self.set_list = []
    self.sites = []     # (follow set id, reaches_end)
    self.decisions = []  # generated predictor code
    self.alt_fns = []   # generated alternative functions
    self.guards = {}    # predicate code -> guard function name
    self.ndec = 0
    self.global_follow = {r.name: set() for r in rules}
    self.compute_global_follow()

  # ---- sets
  def set_id(self, toks):
    key = frozenset(toks)
    if key not in self.sets:
      self.sets[key] = len(self.set_list)
      self.set_list.append(sorted(key))
    return self.sets[key]

  # ---- local follow: walk a rule's structure with the continuation set
  def seq_follow(self, elems, after, visit):
    """after = (tokens, reaches_end).  Calls visit(elem, follow) for each
    element (follow = what may come after it within the rule)."""
    follows = [None] * len(elems)
    cur = (set(after[0]), after[1])
    for k in range(len(elems) - 1, -1, -1):
      follows[k] = cur
      e = elems[k]
      f, nl, _ = self.A.elem_info(e)
      if isinstance(e, Pred):
        continue
      if nl:
        cur = (cur[0] | set(f), cur[1])
      else:
        cur = (set(f), False)
    for e, fo in zip(elems, follows):
      visit(e, fo)
      if isinstance(e, Block):
        inner = fo
        if e.kind in ('*', '+'):
          f, _, _ = self.A.elem_info(e)
          inner = (fo[0] | set(f), fo[1])
        for a in e.alts:
          self.seq_follow(a.elems, inner, visit)

  def rule_walk(self, r, visit):
    if r.lr:
      primary, loop = r.lr
      lf, _, _ = self.A.alts_info([a for _, a in loop])
      after = (set(lf), True)
      for a in primary:
        self.seq_follow(a.elems, after, visit)
      for _, a in loop:
        self.seq_follow(a.elems, after, visit)
    else:
      for a in r.alts:
        self.seq_follow(a.elems, (set(), True), visit)

  def compute_global_follow(self):
    calls = []  # (callee, caller, follow tokens, reaches_end)
    for r in self.rules:
      def visit(e, fo, r=r):
        if isinstance(e, Ref):
          calls.append((e.name, r.name, fo[0], fo[1]))
      self.rule_walk(r, visit)
    changed = True
    while changed:
      changed = False
      for callee, caller, toks, end in calls:
        s = self.global_follow[callee]
        before = len(s)
        s |= toks
        if end:
          s |= self.global_follow[caller]
        if len(s) != before:
          changed = True

  # ---- guards
  def guard_expr(self, code):
    code = re.sub(r'_input->LA\(', 'LA(', code)
    code = re.sub(r'\b([A-Z][A-Za-z0-9_]*)\b(?!\s*\()',
                  lambda m: f'{self.P}::{m.group(1)}', code)
    return code

  def cand_test(self, first, extra=None):
    """C++ condition: the next token `la` can start this path."""
    plain = [t for t, g in first.items() if g is None]
    guarded = [(t, g) for t, g in first.items() if g is not None]
    parts = []
    if plain:
      parts.append(f'inSet({self.set_id(plain)}, la)')
    for t, g in sorted(guarded):
      parts.append(f'(la == {self.tok(t)} && ({self.guard_expr(g)}))')
    if extra:
      parts.append(extra)
    return ' || '.join(parts) if parts else 'false'

  def tok(self, name):
    if name == 'EOF':
      return 'antlr4::Token::EOF'
    return f'{self.P}::{name}'

  # ---- code for a sequence
  def gen_seq(self, elems, rule, ind, follow_of):
    out = []
    for e in elems:
      out += self.gen_elem(e, rule, ind, follow_of)
    return out

  def gen_elem(self, e, rule, ind, follow_of):
    sp = ' ' * ind
    if isinstance(e, Tok):
      return [f'{sp}if (!match({self.tok(e.name)}, c)) return false;']
    if isinstance(e, Pred):
      return [f'{sp}if (!({self.guard_expr(e.code)})) return fail();']
    if isinstance(e, Ref):
      fo = follow_of[id(e)]
      site = len(self.sites)
      self.sites.append((self.set_id(fo[0]), fo[1], e.name, rule.name))
      callee = self.rmap[e.name]
      if callee.lr:
        prec = e.prec if e.prec is not None else 0
        return [f'{sp}if (!r_{e.name}(c, {site}, {prec})) return false;']
      return [f'{sp}if (!r_{e.name}(c, {site})) return false;']
    # Block
    if e.kind == '' and len(e.alts) == 1:
      return self.gen_seq(e.alts[0].elems, rule, ind, follow_of)
    fo = follow_of[id(e)]
    fns = [self.gen_alt_fn(a, rule, follow_of) for a in e.alts]
    n = len(fns)
    lines = []
    calls = [f'{sp}    case {k + 1}: if (!{fn}(c)) return false; break;'
             for k, fn in enumerate(fns)]
    if e.kind == '':
      d = self.gen_decision(rule, e.alts, fns, fo, exit_opt=False, loop=False)
      lines.append(f'{sp}switch ({d}()) {{')
      lines += calls
      lines.append(f'{sp}    default: return fail();')
      lines.append(f'{sp}}}')
    elif e.kind == '?':
      d = self.gen_decision(rule, e.alts, fns, fo, exit_opt=True, loop=False)
      lines.append(f'{sp}switch ({d}()) {{')
      lines += calls
      lines.append(f'{sp}    case {n + 1}: break;')
      lines.append(f'{sp}    default: return fail();')
      lines.append(f'{sp}}}')
    else:
      f, _, _ = self.A.elem_info(e)
      inner = (fo[0] | set(f), fo[1])
      if e.kind == '+':
        d0 = self.gen_decision(rule, e.alts, fns, inner, exit_opt=False,
                               loop=False)
        lines.append(f'{sp}switch ({d0}()) {{')
        lines += calls
        lines.append(f'{sp}    default: return fail();')
        lines.append(f'{sp}}}')
      d = self.gen_decision(rule, e.alts, fns, fo, exit_opt=True, loop=True)
      lines.append(f'{sp}for (;;) {{')
      lines.append(f'{sp}  const int alt = {d}();')
      lines.append(f'{sp}  if (alt == {n + 1}) break;')
      lines.append(f'{sp}  switch (alt) {{')
      lines += ['  ' + l for l in calls]
      lines.append(f'{sp}      default: return fail();')
      lines.append(f'{sp}  }}')
      lines.append(f'{sp}}}')
    return lines

  def gen_alt_fn(self, alt, rule, follow_of):
    name = f'a{len(self.alt_fns)}'
    self.alt_fns.append(None)
    idx = len(self.alt_fns) - 1
    body = self.gen_seq(alt.elems, rule, 2, follow_of)
    code = [f'bool {self.C}::{name}(antlr4::ParserRuleContext* c) {{',
            '  (void)c;'] + body + ['  return true;', '}', '']
    self.alt_fns[idx] = (name, code)
    return name

  def gen_decision(self, rule, alts, fns, fo, exit_opt, loop, precs=None):
    """A predictor: returns 1..len(alts) for an alternative, len(alts)+1 for
    the exit (when exit_opt), 0 when no alternative fits."""
    d = f'd{self.ndec}'
    self.ndec += 1
    infos = [self.A.seq_info(a.elems) for a in alts]
    # what may follow the decision block (the exit option) and what may
    # follow one alternative (for a loop: another iteration or the exit)
    if loop:
      f_all, _, _ = self.A.alts_info(alts)
      after = (fo[0] | set(f_all), fo[1])
    else:
      after = fo
    gfollow = self.global_follow[rule.name]
    # static LL(1) check
    la_sets = []
    static = precs is None
    for f, nl, ng in infos:
      if any(g is not None for g in f.values()) or (nl and ng is not None):
        static = False
      s = set(f)
      if nl:
        s |= after[0]
        if after[1]:
          s |= gfollow
      la_sets.append(s)
    if exit_opt:
      s = set(fo[0])
      if fo[1]:
        s |= gfollow
      la_sets.append(s)
    if static:
      seen = set()
      for s in la_sets:
        if s & seen:
          static = False
          break
        seen |= s
    n = len(alts)
    after_id = self.set_id(after[0])
    fo_id = self.set_id(fo[0])
    gid = self.set_id(gfollow)
    lines = [f'int {self.C}::{d}({"int prec" if precs else ""}) {{',
             '  const size_t la = LA(1);']
    if static:
      nullable_alt = None
      for k, (f, nl, ng) in enumerate(infos):
        if nl:
          nullable_alt = k + 1
      for k, (f, nl, ng) in enumerate(infos):
        if f:
          lines.append(f'  if (inSet({self.set_id(f)}, la)) return {k + 1};')
      if exit_opt:
        default = n + 1
      elif nullable_alt:
        default = nullable_alt
      else:
        default = 0
      lines.append(f'  return {default};')
    else:
      lines.append(f'  int cand[{n + 1}];')
      lines.append('  int nc = 0;')
      for k, (f, nl, ng) in enumerate(infos):
        extra = None
        if nl:
          extra = f'followOk(la, {after_id}, {str(after[1]).lower()}, {gid})'
          if ng is not None:
            extra = f'(({self.guard_expr(ng)}) && {extra})'
        cond = self.cand_test(f, extra)
        if precs:
          cond = f'{precs[k]} >= prec && ({cond})'
        lines.append(f'  if ({cond}) cand[nc++] = {k + 1};')
      if exit_opt:
        lines.append(f'  if (followOk(la, {fo_id}, {str(fo[1]).lower()}, '
                     f'{gid})) cand[nc++] = {n + 1};')
      fn_table = ', '.join(f'&{self.C}::{fn}' for fn in fns)
      lines.append(f'  static constexpr AltFn kAlts[] = {{{fn_table}}};')
      lines.append(f'  return resolve(cand, nc, kAlts, {n}, {after_id}, '
                   f'{str(after[1]).lower()}, {gid});')
    lines += ['}', '']
    self.decisions.append((d, bool(precs), lines))
    return d

  # ---- rules
  def gen_rule(self, r):
    follow_of = {}

    def visit(e, fo):
      follow_of[id(e)] = fo
    self.rule_walk(r, visit)
    P, C = self.P, self.C
    cls = f'{P}::{ctx_class(r.name)}'
    lines = []
    lr = r.lr is not None
    labeled = any(a.label for a in r.alts)
    sig_extra = ', int prec' if lr else ''
    # the body
    body = []
    if lr:
      primary, loop = r.lr
      pblock = Block(primary)
      lf, _, _ = self.A.alts_info([a for _, a in loop])
      pfo = (set(lf), True)
      follow_of[id(pblock)] = pfo
      body += self.gen_elem(pblock, r, 2, follow_of)
      fns = [self.gen_alt_fn(a, r, follow_of) for _, a in loop]
      d = self.gen_decision(r, [a for _, a in loop], fns, (set(), True),
                            exit_opt=True, loop=True,
                            precs=[p for p, _ in loop])
      n = len(loop)
      body.append('  for (;;) {')
      body.append(f'    const int alt = {d}(prec);')
      body.append(f'    if (alt == {n + 1}) break;')
      body.append('    if (alt == 0) return fail();')
      body.append(f'    if (m_build) c = pushRecursion(c, newCtx<{cls}>(p, site));')
      body.append('    switch (alt) {')
      for k, fn in enumerate(fns):
        body.append(f'      case {k + 1}: if (!{fn}(c)) return false; break;')
      body.append('    }')
      body.append('  }')
    elif len(r.alts) == 1:
      body += self.gen_seq(r.alts[0].elems, r, 2, follow_of)
    else:
      fns = [self.gen_alt_fn(a, r, follow_of) for a in r.alts]
      d = self.gen_decision(r, r.alts, fns, (set(), True), exit_opt=False,
                            loop=False)
      body.append(f'  switch ({d}()) {{')
      for k, (a, fn) in enumerate(zip(r.alts, fns)):
        if labeled:
          body.append(f'    case {k + 1}:')
          body.append(f'      if (m_build) c = relabel<{P}::{ctx_class(a.label)}>'
                      f'(static_cast<{cls}*>(c), p);')
          body.append(f'      if (!{fn}(c)) return false;')
          body.append('      break;')
        else:
          body.append(f'    case {k + 1}: if (!{fn}(c)) return false; break;')
      body.append('    default: return fail();')
      body.append('  }')
    lines.append(f'bool {C}::b_{r.name}(antlr4::ParserRuleContext*& c, '
                 f'antlr4::ParserRuleContext* p, uint32_t site{sig_extra}) {{')
    lines.append('  (void)p; (void)site;')
    lines += body
    lines.append('  return true;')
    lines.append('}')
    lines.append('')
    # the wrapper
    prec_arg = 'prec' if lr else '0'
    lines.append(f'bool {C}::r_{r.name}(antlr4::ParserRuleContext* p, '
                 f'uint32_t site{sig_extra}) {{')
    lines.append(f'  RuleFrame frame(this, {P}::{rule_const(r.name)}, '
                 f'{prec_arg}, site);')
    lines.append('  if (frame.done()) return frame.result();')
    lines.append('  antlr4::ParserRuleContext* c = nullptr;')
    if lr:
      lines.append(f'  if (m_build) c = startRecursion(newCtx<{cls}>(p, site));')
    else:
      lines.append(f'  if (m_build) c = startRule(newCtx<{cls}>(p, site), p);')
    lines.append(f'  const bool ok = b_{r.name}(c, p, site{", prec" if lr else ""});')
    if lr:
      lines.append('  if (ok && m_build) endRecursion(c, p);')
    else:
      lines.append('  if (ok && m_build) endRule(c);')
    lines.append('  return frame.finish(ok);')
    lines.append('}')
    lines.append('')
    return lines

  def generate(self, out_cpp, out_h, header_rel):
    rule_code = []
    for r in self.rules:
      rule_code += self.gen_rule(r)
    P, C = self.P, self.C
    start = self.rmap[self.start]
    # ---- header
    h = []
    guard = f'SURELOG_{C.upper()}_H'
    h.append(f'// Generated by scripts/generate_rd_parser.py from {P}.g4: '
             'DO NOT EDIT.')
    h.append(f'#ifndef {guard}')
    h.append(f'#define {guard}')
    h.append('#pragma once')
    h.append('')
    h.append('#include <Surelog/SourceCompile/RdParser/RdParserBase.h>')
    h.append('')
    h.append(f'#include <parser/{P}.h>')
    h.append('')
    h.append('namespace SURELOG::rd {')
    h.append('')
    h.append(f'class {C} final : public RdParserBase {{')
    h.append(' public:')
    h.append(f'  explicit {C}(antlr4::TokenStream* tokens);')
    h.append(f'  ~{C}() override = default;')
    h.append('')
    h.append(f'  // Parses `{self.start}`; nullptr when the input is not '
             'valid (or too deep).')
    h.append(f'  {P}::{ctx_class(self.start)}* parse();')
    h.append('')
    h.append(f'  static constexpr size_t kTokenCapacity = {self.token_cap};')
    h.append('')
    h.append(' private:')
    h.append(f'  using AltFn = bool ({C}::*)(antlr4::ParserRuleContext*);')
    h.append('  int resolve(const int* cand, int nc, const AltFn* fns, int nalts,')
    h.append('              uint32_t afterSet, bool afterEnd, uint32_t ruleFollow);')
    for r in self.rules:
      extra = ', int prec' if r.lr else ''
      h.append(f'  bool r_{r.name}(antlr4::ParserRuleContext* p, uint32_t site{extra});')
      h.append(f'  bool b_{r.name}(antlr4::ParserRuleContext*& c, '
               f'antlr4::ParserRuleContext* p, uint32_t site{extra});')
    for name, _ in self.alt_fns:
      h.append(f'  bool {name}(antlr4::ParserRuleContext* c);')
    for d, has_prec, _ in self.decisions:
      h.append(f'  int {d}({"int prec" if has_prec else ""});')
    h.append('};')
    h.append('')
    h.append('}  // namespace SURELOG::rd')
    h.append('')
    h.append(f'#endif  // {guard}')
    # ---- source
    s = []
    s.append(f'// Generated by scripts/generate_rd_parser.py from {P}.g4: '
             'DO NOT EDIT.')
    s.append('// NOLINTBEGIN')
    s.append(f'#include "{header_rel}"')
    s.append('')
    s.append('namespace SURELOG::rd {')
    s.append('')
    s.append('namespace {')
    s.append(f'using T = {P};')
    s.append('const std::vector<std::vector<size_t>>& setTable() {')
    s.append('  static const std::vector<std::vector<size_t>> sets = {')
    for toks in self.set_list:
      s.append('      {' + ', '.join(
          ('antlr4::Token::EOF' if t == 'EOF' else f'T::{t}') for t in toks) + '},')
    s.append('  };')
    s.append('  return sets;')
    s.append('}')
    s.append('const std::vector<RdSite>& siteTable() {')
    s.append('  static const std::vector<RdSite> sites = {')
    for set_id, end, callee, caller in self.sites:
      s.append(f'      {{{set_id}, {str(end).lower()}}},  // {caller} -> {callee}')
    s.append('  };')
    s.append('  return sites;')
    s.append('}')
    s.append('}  // namespace')
    s.append('')
    s.append(f'{C}::{C}(antlr4::TokenStream* tokens)')
    s.append(f'    : RdParserBase(tokens, setTable(), siteTable(), {self.token_cap}) {{}}')
    s.append('')
    s.append(f'{P}::{ctx_class(self.start)}* {C}::parse() {{')
    s.append('  if (!beginParse()) return nullptr;')
    s.append('  antlr4::ParserRuleContext* root = nullptr;')
    s.append(f'  const bool ok = r_{self.start}(nullptr, kNoSite);')
    s.append('  root = m_root;')
    s.append('  if (!ok || root == nullptr) return nullptr;')
    s.append(f'  return static_cast<{P}::{ctx_class(self.start)}*>(root);')
    s.append('}')
    s.append('')
    s.append(f'int {C}::resolve(const int* cand, int nc, const AltFn* fns, int nalts,')
    s.append('                   uint32_t afterSet, bool afterEnd, uint32_t ruleFollow) {')
    s.append('  if (nc == 0) return 0;')
    s.append('  if (nc == 1) return cand[0];')
    s.append('  // The candidate that parses, can be followed by the next token, and')
    s.append('  // gets furthest; the first one on a tie.  The exit consumes nothing.')
    s.append('  int best = 0;')
    s.append('  size_t bestEnd = 0;')
    s.append('  for (int k = 0; k < nc; ++k) {')
    s.append('    const int alt = cand[k];')
    s.append('    if (alt > nalts) {  // the exit: its follow was checked')
    s.append('      if (best == 0) best = alt;')
    s.append('      continue;')
    s.append('    }')
    s.append('    const size_t mark = m_pos;')
    s.append('    const bool build = m_build;')
    s.append('    m_build = false;')
    s.append('    ++m_specDepth;')
    s.append('    ++m_speculations;')
    s.append('    bool ok = (this->*fns[alt - 1])(nullptr);')
    s.append('    --m_specDepth;')
    s.append('    m_build = build;')
    s.append('    const size_t end = m_pos;')
    s.append('    m_pos = mark;')
    s.append('    if (m_abort) return 0;')
    s.append('    if (!ok || !followOk(typeAt(end), afterSet, afterEnd, ruleFollow))')
    s.append('      continue;')
    s.append('    if (best == 0 || end > bestEnd) {')
    s.append('      best = alt;')
    s.append('      bestEnd = end;')
    s.append('    }')
    s.append('  }')
    s.append('  return best;')
    s.append('}')
    s.append('')
    s += rule_code
    for _, code in self.alt_fns:
      s += code
    for _, _, code in self.decisions:
      s += code
    s.append('}  // namespace SURELOG::rd')
    s.append('// NOLINTEND')
    s.append('')
    with open(out_h, 'w') as f:
      f.write('\n'.join(h))
    with open(out_cpp, 'w') as f:
      f.write('\n'.join(s))


def main():
  ap = argparse.ArgumentParser()
  ap.add_argument('--grammar', required=True)
  ap.add_argument('--parser', required=True)
  ap.add_argument('--class', dest='cls', required=True)
  ap.add_argument('--start', required=True)
  ap.add_argument('--token-capacity', type=int, required=True)
  ap.add_argument('--out-cpp', required=True)
  ap.add_argument('--out-h', required=True)
  ap.add_argument('--header-include', required=True)
  args = ap.parse_args()
  rules = G4Parser(lex_g4(open(args.grammar).read())).grammar()
  for k, r in enumerate(rules):
    r.index = k
    rewrite_left_recursion(r)
  ana = Analysis(rules)
  gen = Gen(rules, args.parser, args.cls, args.start, ana)
  gen.token_cap = args.token_capacity
  gen.generate(args.out_cpp, args.out_h, args.header_include)
  print(f'{len(rules)} rules, {gen.ndec} decisions, {len(gen.alt_fns)} '
        f'alternative functions, {len(gen.set_list)} token sets, '
        f'{len(gen.sites)} call sites')


if __name__ == '__main__':
  main()
