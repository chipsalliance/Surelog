#!/usr/bin/env python3
"""Generate controllable / observable variants of the third-party VHDL tests.

Most cases of the upstream VHDL suites (GHDL, nvc, VESTs, ...) have a top
entity WITHOUT PORTS: everything is internal signals.  A synthesis flow
reading such a case keeps nothing (no output depends on anything), and one
that drives the case from a testbench cannot reach it.  For each case, this
script writes a variant of the file holding the top entity in which the
architecture's signals become ports of the entity:

  * a signal nothing in the architecture drives becomes an `in` port --
    CONTROLLABLE (its initial value is kept as the port default);
  * a signal the architecture drives becomes an `out` port -- OBSERVABLE
    (VHDL-2008 lets the architecture read it back).

A case with simulation timing is a testbench around some logic: its
stimulus -- a process with a `wait for` or a bare `wait;`, and a clock
oscillator (`clk <= not clk after 5 ns`) -- is removed from the variant, so
what it drove becomes an `in` port.  If what is left still uses time (an
`after` delay, `now`, a file), the variant's command line has `-synth`,
which drops those constructs as synthesis does.  A case that uses `now` or
files outside its stimulus is left out (`timed`).

Everything else in the file is copied verbatim.  A signal is left internal
whenever the script cannot be sure: its type uses a name declared in the
architecture or the entity that cannot move to a package the port clause
sees (one reading a generic, a signal, an access or file type), it is
passed to a procedure whose formals are not in the case's own files (or is
overloaded), aliased, or connected to an instance -- or a block -- whose
port modes are not in the case's own files.  The declarations a port's type
needs (types, subtypes, constants, and the subprograms they use, bodies
in a package body) move to a package <top>_cob_pkg in front of the entity.

The upstream suites are never modified.  The variants form sibling suites,
third_party/tests/<Suite>Cob/, with a batch.txt that names the generated file
in place of the original one and reaches the case's other files where they
are, so the same Surelog command line runs on them.

A case that is nothing but packages has no design to synthesize at all.  For
such a case the script writes a USER of its packages, <file>.use.vhd[l], run
after the case's own files: an entity whose `in` ports drive each function
and procedure of the packages and whose `out` ports observe their results,
the packages' constants and a pass-through of each of their types.  Every
use is analyzed and synthesized on its own with GHDL (`--ghdl`, from PATH by
default), and only those GHDL synthesizes are kept; without GHDL no user is
written.

  scripts/gen_vhdl_cob.py              # regenerate every <Suite>Cob
  scripts/gen_vhdl_cob.py GhdlSynth    # one suite
  scripts/gen_vhdl_cob.py --stats      # report only, write nothing
"""

import argparse
import collections
import concurrent.futures
import glob
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..',
                    'third_party', 'tests')
SUITES = ['GhdlGna', 'GhdlSanity', 'GhdlSynth', 'GhdlVests', 'NvcRegress',
          'NvcUnit', 'VhdlCompliance']
SUFFIX = 'Cob'
LICENSE_FILES = ('COPYING', 'COPYING.md', 'LICENSE', 'LICENSE.md', 'AUTHORS.md')

# ---------------------------------------------------------------- tokenizer

Tok = collections.namedtuple('Tok', 'kind text start end')  # text lowercased

_OPS = ['<=', '=>', ':=', '/=', '>=', '**', '<>', '??', '?=', '?/=', '?<',
        '?<=', '?>', '?>=', '<<', '>>']
_OPS.sort(key=len, reverse=True)


BIT_STRING_BASES = {'b', 'o', 'x', 'd', 'ub', 'uo', 'ux', 'sb', 'so', 'sx'}


def tokenize(src):
  toks = []
  i, n = 0, len(src)
  while i < n:
    c = src[i]
    if c.isspace():
      i += 1
    elif src.startswith('--', i):
      # a comment ends at the end of the line, CR alone included
      m = re.compile(r'[\n\r\v\f]').search(src, i)
      i = n if m is None else m.start()
    elif src.startswith('/*', i):
      j = src.find('*/', i + 2)
      i = n if j < 0 else j + 2
    elif c == '"' or c == '%':
      j = i + 1
      while j < n:
        if src[j] == c:
          if j + 1 < n and src[j + 1] == c:
            j += 2
            continue
          break
        if src[j] == '\n':
          break
        j += 1
      toks.append(Tok('str', src[i:j + 1].lower(), i, j + 1))
      i = j + 1
    elif c == '\\':
      j = src.find('\\', i + 1)
      j = n - 1 if j < 0 else j
      toks.append(Tok('id', src[i:j + 1], i, j + 1))
      i = j + 1
    elif c == "'":
      prev = toks[-1] if toks else None
      tick = prev is not None and (prev.kind == 'id' or prev.text in (')', ']'))
      if not tick and i + 2 < n and src[i + 2] == "'":
        toks.append(Tok('chr', src[i:i + 3], i, i + 3))
        i += 3
      else:
        toks.append(Tok('op', "'", i, i + 1))
        i += 1
    elif c.isalpha():
      j = i + 1
      while j < n and (src[j].isalnum() or src[j] == '_'):
        j += 1
      # a bit string literal: x"0F", 8ux"F" -- only after a base
      # specifier: `report"text"` is the keyword and a string
      if j < n and src[j] == '"' and \
          src[i:j].lower() in BIT_STRING_BASES:
        k = src.find('"', j + 1)
        k = n - 1 if k < 0 else k
        toks.append(Tok('str', src[i:k + 1].lower(), i, k + 1))
        i = k + 1
      else:
        toks.append(Tok('id', src[i:j].lower(), i, j))
        i = j
    elif c.isdigit():
      m = re.compile(r'\d[\d_]*(#[\w.]*#|\.[\d_]+)?([eE][+-]?\d+)?'
                     r'([a-zA-Z]+"[^"]*")?').match(src, i)
      toks.append(Tok('num', m.group(0).lower(), i, m.end()))
      i = m.end()
    else:
      for op in _OPS:
        if src.startswith(op, i):
          toks.append(Tok('op', op, i, i + len(op)))
          i += len(op)
          break
      else:
        toks.append(Tok('op', c, i, i + 1))
        i += 1
  return toks


# ----------------------------------------------------------------- structure

class Unsure(Exception):
  """The source is beyond what this script parses with confidence."""


def match_paren(toks, i):
  """Index of the `)` matching the `(` at toks[i]."""
  depth = 0
  for j in range(i, len(toks)):
    if toks[j].text == '(':
      depth += 1
    elif toks[j].text == ')':
      depth -= 1
      if depth == 0:
        return j
  raise Unsure('unbalanced parentheses')


def skip_to(toks, i, words, stop=(';',)):
  """First index >= i at paren depth 0 whose text is in `words`, or None if a
  `stop` token comes first."""
  depth = 0
  for j in range(i, len(toks)):
    t = toks[j].text
    if t == '(':
      depth += 1
    elif t == ')':
      depth -= 1
    elif depth == 0:
      if t in words:
        return j
      if t in stop:
        return None
  return None


def opener(toks, i):
  """Is toks[i] a keyword that opens a construct closed by `end`?"""
  t = toks[i].text
  prev = toks[i - 1].text if i > 0 else ''
  if toks[i].kind != 'id' or prev == 'end' or \
      (prev == 'postponed' and i > 1 and toks[i - 2].text == 'end'):
    return False
  nxt = toks[i + 1].text if i + 1 < len(toks) else ''
  if t == 'generate':
    # the `generate` of an `elsif` / `else` alternative of an if-generate
    # (VHDL-2008) opens nothing: the `end generate` closes the whole
    k = i - 1
    while k >= 0 and toks[k].text not in (';', 'begin', 'generate', 'is',
                                          'then', '=>', 'end'):
      if toks[k].text in ('elsif', 'else'):
        return False
      k -= 1
    return True
  if t in ('process', 'block', 'record', 'units', 'loop'):
    return True
  if t == 'protected':
    return True
  if t == 'if':
    j = skip_to(toks, i + 1, ('then', 'generate'))
    return j is not None and toks[j].text == 'then'
  if t == 'case':
    j = skip_to(toks, i + 1, ('is', 'generate'))
    return j is not None and toks[j].text == 'is'
  if t == 'component':
    return prev != ':'
  if t in ('function', 'procedure'):
    if prev == ':':  # the entity class of an attribute specification
      return False
    j = skip_to(toks, i + 1, ('is',))
    if j is None:
      return False
    return toks[j + 1].text != 'new'
  if t in ('package', 'view', 'context'):
    if prev in ('use', '.', ':'):
      return False
    j = skip_to(toks, i + 1, ('is',))
    return j is not None and toks[j + 1].text != 'new'
  return False


def find_end(toks, i):
  """From the token after an opener, the index of the `end` that closes it."""
  depth = 1
  for j in range(i, len(toks)):
    if toks[j].text == 'end' and toks[j].kind == 'id':
      depth -= 1
      if depth == 0:
        return j
    elif opener(toks, j):
      depth += 1
  raise Unsure('no matching end')


def entities(toks):
  out = {}
  for i in range(len(toks) - 2):
    if (toks[i].text == 'entity' and toks[i + 2].text == 'is' and
        toks[i + 1].kind == 'id' and (i == 0 or toks[i - 1].text != ':')):
      out[toks[i + 1].text] = i
  return out


def entity_parts(toks, i):
  """(generic_clause, port_clause, decl_start, end) of the entity at i.
  A clause is (index of keyword, index of closing `)`) or None."""
  j = i + 3
  generic = port = None
  if toks[j].text == 'generic':
    close = match_paren(toks, j + 1)
    generic = (j, close)
    j = close + 2
  if toks[j].text == 'port':
    close = match_paren(toks, j + 1)
    port = (j, close)
    j = close + 2
  return generic, port, j, find_end(toks, j)


def architectures(toks, entity):
  out = []
  for i in range(len(toks) - 4):
    if (toks[i].text == 'architecture' and toks[i + 2].text == 'of' and
        toks[i + 3].text == entity and toks[i + 4].text == 'is'):
      out.append(i)
  return out


def arch_parts(toks, i):
  """(declarative start, index of `begin`, index of `end`)."""
  j = i + 5
  depth = 0
  while j < len(toks):
    if toks[j].text == 'begin' and depth == 0:
      return i + 5, j, find_end(toks, j + 1)
    if opener(toks, j):
      j = find_end(toks, j + 1)
    j += 1
  raise Unsure('architecture has no begin')


def port_modes(toks, clause):
  """{port: mode} of a port clause (start of `port`, closing paren)."""
  modes = {}
  j = clause[0] + 2
  while j < clause[1]:
    k = skip_to(toks, j, (';',), stop=())
    k = clause[1] if k is None or k > clause[1] else k
    colon = skip_to(toks, j, (':',), stop=(';',))
    if colon is not None and colon < k:
      names = [t.text for t in toks[j:colon] if t.kind == 'id' and
               t.text != 'signal']
      mode = toks[colon + 1].text
      if mode == 'view':
        # a mode view (VHDL-2019) gives each element its own mode
        mode = None
      elif mode not in ('in', 'out', 'inout', 'buffer', 'linkage'):
        mode = 'in'
      for n in names:
        modes[n] = mode
    j = k + 1
  return modes


def unit_port_modes(toks):
  """{entity or component name: {port: mode}} for every unit in the tokens."""
  units = {}
  for i in range(len(toks) - 2):
    t = toks[i].text
    if t == 'entity' and toks[i + 2].text == 'is' and (
        i == 0 or toks[i - 1].text != ':'):
      name = toks[i + 1].text
    elif t == 'component' and (i == 0 or toks[i - 1].text not in (':', 'end')):
      name = toks[i + 1].text
    else:
      continue
    j = i + 2 + (toks[i + 2].text == 'is')
    if toks[j].text == 'generic':
      j = match_paren(toks, j + 1) + 2
    units[name] = port_modes(toks, (j, match_paren(toks, j + 1))) \
        if toks[j].text == 'port' else {}
  return units


def declared_names(toks, start, end):
  """Names declared at depth 0 of a declarative region, and whether it has
  use clauses of its own."""
  names, uses = set(), False
  j = start
  while j < end:
    t = toks[j].text
    if t == 'use' and toks[j - 1].text in (';', 'is'):
      # a use clause (not the `use` of a configuration specification,
      # `for u : comp use entity work.e;`)
      uses = True
    elif t in ('type', 'subtype', 'constant', 'alias', 'attribute', 'file',
               'component', 'function', 'procedure', 'variable', 'shared',
               'group', 'package', 'impure', 'pure'):
      k = j + 1
      while toks[k].text in ('variable', 'function', 'procedure'):
        k += 1
      colon = skip_to(toks, k, (':', 'is'), stop=(';',))
      stop = colon if colon is not None else k + 1
      names.update(x.text for x in toks[k:stop] if x.kind == 'id')
      if t in ('type',) and toks[skip_to(toks, k, ('is',)) or k].text == 'is':
        # enumeration literals are visible names too
        is_ = skip_to(toks, k, ('is',))
        if is_ is not None and toks[is_ + 1].text == '(':
          close = match_paren(toks, is_ + 1)
          names.update(x.text for x in toks[is_ + 1:close] if x.kind == 'id')
    if opener(toks, j):
      j = find_end(toks, j + 1)
    j += 1
  return names, uses


# -------------------------------------------------------------- the analysis

# Simulation time or files.  A bare `wait;` is NOT among them: upstream
# self-checks are one-shot processes (`process begin ... assert ...; wait;
# end process;`) that run once at time 0, and so are std.env.stop / finish.
TIMED = {'after', 'now', 'file', 'textio', 'transport'}


def is_timed(toks, begin, end, decl_start):
  for j in range(decl_start, end):
    t = toks[j].text
    if t in TIMED and toks[j].kind == 'id' and toks[j - 1].text != "'":
      return True
    if t == 'wait' and toks[j + 1].text in ('for', 'on'):
      return True
  return False


# The processes `-synth` drops: one with a `wait for` (a timeout) or a bare
# `wait;` -- a stimulus or a one-shot check, which synthesis does not model.
def dropped_processes(toks, begin, end):
  """[(first, last)] token spans of what -synth drops: a process with a
  `wait for` or a bare `wait;`, and an oscillator, a concurrent assignment
  delayed with `after` that reads its own target (clk <= not clk after
  5 ns)."""
  spans = []
  in_process = []
  j = begin + 1
  while j < end:
    if toks[j].text == 'process' and toks[j - 1].text != 'end':
      k = j + 1
      while k < end and not (toks[k].text == 'end' and
                             toks[k + 1].text in ('process', 'postponed')):
        k += 1
      drop = False
      for w in range(j, k):
        if toks[w].text != 'wait':
          continue
        semi = skip_to(toks, w, (';',), stop=())
        clause = {t.text for t in toks[w + 1:semi or k]}
        if 'for' in clause or not clause & {'until', 'on'}:
          drop = True
          break
      if drop:
        first = j
        if toks[first - 1].text == 'postponed':
          first -= 1
        if toks[first - 1].text == ':' and toks[first - 2].kind == 'id':
          first -= 2
        last = skip_to(toks, k, (';',), stop=())
        spans.append((first, last if last is not None else k))
      in_process.append((j, k))
      j = k + 1
      continue
    j += 1
  for st in statement_starts(toks, begin, end):
    if any(a <= st <= b for a, b in in_process):
      continue
    k = st
    if toks[k].kind == 'id' and toks[k + 1].text == ':':
      k += 2  # a label
    if toks[k].kind != 'id':
      continue
    semi = skip_to(toks, k, (';',), stop=())
    if semi is None:
      continue
    arrow = next((m for m in range(k, semi) if toks[m].text == '<='), None)
    if arrow is None:
      continue
    rhs = {t.text for t in toks[arrow + 1:semi]}
    if 'after' in rhs and toks[k].text in rhs:
      spans.append((st, semi))
  # a labelled statement starts twice (at its label and after it): one span
  merged = []
  for a, b in sorted(spans):
    if merged and a <= merged[-1][1]:
      merged[-1] = (merged[-1][0], max(b, merged[-1][1]))
    else:
      merged.append((a, b))
  return merged


# What -synth keeps must not need simulation time or files: a statement
# using them is dropped and what it drives would vanish.  A delay (`after`,
# `transport`) is only ignored.
SYNTH_TIMED = {'now', 'file', 'textio', 'readline', 'writeline', 'endfile',
               'file_open', 'file_close'}


def timed_outside(toks, begin, end, spans):
  for j in range(begin + 1, end):
    if any(a <= j <= b for a, b in spans):
      continue
    if toks[j].text in SYNTH_TIMED and toks[j].kind == 'id' and \
        toks[j - 1].text != "'":
      return True
  return False


def needs_synth(src, top):
  """Does the variant of top need -synth (it reads simulation time)?"""
  try:
    toks = tokenize(src)
    archs = architectures(toks, top)
    if len(archs) != 1:
      return False
    dstart, begin, aend = arch_parts(toks, archs[-1])
    return is_timed(toks, begin, aend, dstart)
  except (Unsure, IndexError, ValueError):
    return False


Signal = collections.namedtuple('Signal', 'names first semi colon init')


def signal_decls(toks, start, end):
  out = []
  j = start
  while j < end:
    if toks[j].text == '(':  # a subprogram's parameter list
      j = match_paren(toks, j) + 1
      continue
    if toks[j].text == 'signal' and toks[j - 1].text not in ('<<', ':'):
      # not <<signal, nor the entity class of an attribute specification
      semi = skip_to(toks, j, (';',), stop=())
      colon = skip_to(toks, j, (':',))
      if colon is None or semi is None:
        raise Unsure('malformed signal declaration')
      init = skip_to(toks, colon, (':=',))
      names = [t.text for t in toks[j + 1:colon] if t.kind == 'id']
      out.append(Signal(names, j, semi, colon, init))
      j = semi
    elif opener(toks, j):
      j = find_end(toks, j + 1)
    j += 1
  return out


STMT_START = {';', 'begin', 'then', 'else', 'loop', 'generate', 'is'}


def statement_starts(toks, begin, end):
  """Indices in the statement part at which a statement can start."""
  starts = []
  when_open = []  # paren depth of each `when` awaiting its `=>`
  depth = 0
  for j in range(begin + 1, end):
    prev = toks[j - 1]
    t = toks[j].text
    if prev.text == '(':
      depth += 1
    elif prev.text == ')':
      depth -= 1
    start = False
    if depth == 0:
      if prev.text in STMT_START:
        start = True
      elif prev.text == '=>' and toks[skip_back(toks, j - 1)].text == 'when':
        start = True
      elif prev.text == ':' and j >= 2 and (j - 2) in starts:
        start = True  # after a label
      elif prev.text == 'select' or (prev.text == '?' and
                                     toks[j - 2].text == 'select'):
        start = True
    if start:
      starts.append(j)
  return starts


def skip_back(toks, j):
  """From the `=>` at j, the index of the `when` (or other keyword) that
  begins its choice list."""
  depth = 0
  k = j - 1
  while k > 0:
    t = toks[k].text
    if t == ')':
      depth += 1
    elif t == '(':
      if depth == 0:
        return k
      depth -= 1
    elif depth == 0 and (t in ('when', ',', ';', 'is', 'begin', 'map') or
                         t in STMT_START):
      return k
    k -= 1
  return k


def block_port_modes(toks, pm):
  """{port: mode} of the block header whose `port map` is at pm: the port
  clause right before it, or None."""
  if toks[pm - 1].text != ';' or toks[pm - 2].text != ')':
    return None
  depth = 0
  for o in range(pm - 2, 0, -1):
    if toks[o].text == ')':
      depth += 1
    elif toks[o].text == '(':
      depth -= 1
      if depth == 0:
        if toks[o - 1].text != 'port':
          return None
        return port_modes(toks, (o - 1, pm - 2))
  return None


def classify(toks, begin, end, sigs, units, skip=(), why=None, procs=None):
  """{signal: 'out' | 'in' | None (leave internal)}.  What is in a span of
  skip (a process -synth drops) neither drives nor reads.  `why`, a dict,
  gets the reason of each None.  `procs` are the known procedures
  (procedure_formals)."""
  names = set(sigs)
  driven, read, unsure = set(), set(), set()
  targets = set()  # token indices that are assignment targets

  def skipped(j):
    return any(a <= j <= b for a, b in skip)

  for s in statement_starts(toks, begin, end):
    if skipped(s):
      continue
    t = toks[s]
    # label
    if t.kind == 'id' and toks[s + 1].text == ':':
      continue
    if t.text in ('postponed',):
      continue
    if t.text == '(':  # aggregate target
      close = match_paren(toks, s)
      if toks[close + 1].text == '<=':
        for k in range(s, close):
          if toks[k].text in names:
            driven.add(toks[k].text)
            targets.add(k)
      continue
    if t.kind != 'id':
      continue
    # a target: name, selections, then <=
    k = s + 1
    while k < end:
      if toks[k].text == '(':
        k = match_paren(toks, k) + 1
      elif toks[k].text == '.' and toks[k + 1].kind == 'id':
        k += 2
      else:
        break
    if toks[k].text == '<=':
      if t.text in names:
        driven.add(t.text)
        targets.add(s)
      continue
    if toks[k].text == ':=':
      continue
    # an instance: [entity|component|configuration] name ... port map (..)
    # (not the header of a generate whose body holds one)
    pm = skip_to(toks, s, ('port',), stop=(';', 'generate', 'begin'))
    if pm is not None and toks[pm + 1].text == 'map':
      unit = None
      for k2 in range(s, pm):
        if toks[k2].kind == 'id' and toks[k2].text not in (
            'entity', 'component', 'configuration', 'generic', 'map', 'work'):
          unit = toks[k2].text
          if toks[k2 + 1].text != '.':
            break
      modes = units.get(unit)
      if unit is None and pm == s:
        modes = block_port_modes(toks, s)
      close = match_paren(toks, pm + 2)
      j = pm + 3
      position = 0
      formals = list(modes) if modes else []
      while j < close:
        k3 = skip_to(toks, j, (',',), stop=())
        k3 = close if k3 is None or k3 > close else k3
        arrow = skip_to(toks, j, ('=>',), stop=(',',))
        if arrow is not None and arrow < k3:
          formal = toks[j].text
          # a conversion function or a type conversion of the formal,
          # `to_bit(o) => s`: the formal is its argument
          if modes and formal not in modes and arrow == j + 4 and \
              toks[j + 1].text == '(' and toks[j + 2].text in modes and \
              toks[j + 3].text == ')':
            formal = toks[j + 2].text
          actual = (arrow + 1, k3)
        else:
          formal = formals[position] if position < len(formals) else None
          actual = (j, k3)
        position += 1
        mode = modes.get(formal) if modes else None
        for k4 in range(*actual):
          n = toks[k4].text
          if n not in names:
            continue
          simple = k4 == actual[0]
          if mode == 'in':
            read.add(n)
          elif mode in ('out', 'inout', 'buffer') and simple:
            driven.add(n)
            targets.add(k4)
          else:
            unsure.add(n)
            if why is not None:
              why.setdefault(n, 'instance port of unknown mode'
                             if mode is None else 'instance: not a simple '
                             'actual')
        j = k3 + 1
      continue
    # a procedure call: anything passed may be driven, unless the
    # procedure's formals are known
    if toks[k].text in ('(', ';') and t.text not in (
        'if', 'case', 'for', 'while', 'loop', 'with', 'assert', 'report',
        'return', 'null', 'exit', 'next', 'wait', 'process', 'block',
        'end', 'elsif', 'else', 'when', 'begin'):
      semi = skip_to(toks, s, (';',), stop=())
      if procs and procedure_call(toks, s, semi, names, procs, read, driven,
                                  targets):
        continue
      for k5 in range(s, semi or end):
        if toks[k5].text in names:
          unsure.add(toks[k5].text)
          if why is not None:
            why.setdefault(toks[k5].text, 'passed to a procedure')
  for j in range(begin + 1, end):
    if skipped(j):
      continue
    if j not in targets and toks[j].text in names:
      prev = toks[j - 1].text
      if prev in ('.', "'"):
        continue
      read.add(toks[j].text)
  out = {}
  for n in sigs:
    if n in unsure:
      out[n] = None
    elif n in driven:
      out[n] = 'out'
    elif n in read:
      out[n] = 'in'
    else:
      out[n] = None
      if why is not None:
        why[n] = 'unused'
  return out


def procedure_formals(toks):
  """{procedure: [(formal, mode, class)]} of the procedures declared in the
  tokens.  A name declared with two different lists of formals (overloaded)
  maps to None: which one a call binds is not known here."""
  out = {}
  for i in range(1, len(toks) - 2):
    if toks[i].text != 'procedure' or toks[i - 1].text == 'end' or \
        toks[i + 1].kind != 'id':
      continue
    name = toks[i + 1].text
    if toks[i + 2].text != '(':
      formals = []
    else:
      try:
        close = match_paren(toks, i + 2)
      except Unsure:
        out[name] = None
        continue
      lst = interface_list(toks, i + 3, close)
      if lst is None:
        out[name] = None
        continue
      formals = [(n, mode, cls) for cls, names, mode, _, _ in lst
                 for n in names]
    if name in out and out[name] != formals:
      out[name] = None
    else:
      out[name] = formals
  return out


# std.textio's (and ieee.std_logic_textio's) procedures: the line is an
# inout variable, the value of a write is read, the value of a read is an
# out variable (a signal cannot be one: such a call stays unsure).  The
# overloads differ only in their trailing `in` formals.
_WRITE = [('l', 'inout', 'variable'), ('value', 'in', 'constant'),
          ('justified', 'in', 'constant'), ('field', 'in', 'constant'),
          ('digits', 'in', 'constant')]
_READ = [('l', 'inout', 'variable'), ('value', 'out', 'variable'),
         ('good', 'out', 'variable')]
TEXTIO_FORMALS = {n: _WRITE for n in ('write', 'hwrite', 'owrite', 'bwrite',
                                      'swrite')}
TEXTIO_FORMALS.update({n: _READ for n in ('read', 'hread', 'oread', 'bread',
                                          'sread')})
TEXTIO_FORMALS['writeline'] = [('f', 'inout', 'file'),
                               ('l', 'inout', 'variable')]
TEXTIO_FORMALS['readline'] = [('f', 'in', 'file'), ('l', 'inout', 'variable')]


def merge_formals(*maps):
  out = {}
  for m in maps:
    for n, f in m.items():
      out[n] = f if n not in out or out[n] == f else None
  return out


def procedure_call(toks, s, semi, names, procs, read, driven, targets):
  """Classify the signals passed to the procedure call toks[s:semi] by the
  modes of its formals: False when the procedure or a formal is not known."""
  if semi is None:
    return False
  k = s
  while toks[k + 1].text == '.' and toks[k + 2].kind == 'id':
    k += 2
  formals = procs.get(toks[k].text)
  if formals is None:
    return False
  if toks[k + 1].text == ';':
    return True
  if toks[k + 1].text != '(' or match_paren(toks, k + 1) != semi - 1:
    return False
  by_name = {f[0]: f for f in formals}
  r, d, tg = set(), set(), set()
  for pos, (a, b) in enumerate(split_depth0(toks, k + 2, semi - 1, ',')):
    arrow = skip_to(toks, a, ('=>',), stop=())
    if arrow is not None and arrow < b:
      if arrow != a + 1:
        return False  # a formal part with a conversion or a selection
      f = by_name.get(toks[a].text)
      a = arrow + 1
    else:
      f = formals[pos] if pos < len(formals) else None
    if f is None:
      return False
    _, mode, cls = f
    for k4 in range(a, b):
      n = toks[k4].text
      if n not in names or toks[k4 - 1].text in ('.', "'"):
        continue
      if mode == 'in':
        r.add(n)
      elif mode in ('out', 'inout') and cls == 'signal' and k4 == a:
        d.add(n)
        tg.add(k4)
      else:
        return False
  read |= r
  driven |= d
  targets |= tg
  return True


def signal_aliases(toks, a, b, names):
  """{alias: signals of `names` its aliased name reads} of the alias
  declarations in toks[a:b]."""
  out = {}
  for k in range(a, b):
    if toks[k].text != 'alias' or toks[k + 1].kind != 'id':
      continue
    semi = skip_to(toks, k, (';',), stop=())
    is_ = skip_to(toks, k, ('is',))
    if semi is None or is_ is None or is_ > semi:
      continue
    hit = {toks[j].text for j in range(is_ + 1, semi)
           if toks[j].text in names and toks[j - 1].text not in ('.', "'")}
    if hit:
      out[toks[k + 1].text] = hit
  return out


def type_visible(toks, sig, hidden, arch_uses, std_names):
  """Can the signal's subtype indication be written in the port clause?"""
  stop = sig.init if sig.init is not None else sig.semi
  for k in range(sig.colon + 1, stop):
    t = toks[k]
    if t.kind != 'id':
      continue
    if toks[k - 1].text in ('.', "'"):
      continue
    if t.text in ('bus', 'register'):
      return False
    if t.text in hidden:
      return False
    if arch_uses and t.text not in std_names:
      return False
  return True


STD_NAMES = {
    'bit', 'bit_vector', 'boolean', 'boolean_vector', 'integer',
    'integer_vector', 'natural', 'positive', 'character', 'string',
    'std_logic', 'std_ulogic', 'std_logic_vector', 'std_ulogic_vector',
    'signed', 'unsigned', 'ufixed', 'sfixed', 'range', 'to', 'downto',
    'length', 'high', 'low', 'left', 'right', 'ascending', 'reverse_range',
    'resolved', 'std', 'ieee', 'work', 'standard', 'std_logic_1164',
    'numeric_std', 'numeric_bit', 'mod', 'rem', 'abs', 'and', 'or', 'not',
    'xor', 'nand', 'nor', 'xnor', 'sll', 'srl', 'sla', 'sra', 'rol', 'ror',
}


# -------------------------------------------------------------- the rewrite

Item = collections.namedtuple('Item', 'kind names first last movable')

MOVABLE = ('type', 'subtype', 'constant')
SUBPROGRAMS = ('function', 'procedure', 'pure', 'impure')


def decl_items(toks, start, end, limit=None):
  """The declarations at depth 0 of a declarative region, with the names
  each declares (an enumeration type also declares its literals); at most
  `limit` of them."""
  items = []
  j = start
  while j < end and (limit is None or len(items) < limit):
    first = j
    kind = toks[j].text
    k = j
    while k < end:
      if toks[k].text == '(':
        k = match_paren(toks, k) + 1
        continue
      if opener(toks, k):
        k = find_end(toks, k + 1) + 1
        continue
      if toks[k].text == ';':
        break
      k += 1
    last = min(k, end - 1)
    names = set()
    head = k + 1
    w = first + 1
    while w < last and toks[w].text in ('variable', 'function', 'procedure'):
      w += 1
    stop = skip_to(toks, w, (':', 'is'), stop=(';',))
    stop = last if stop is None or stop > last else stop
    if kind in ('function', 'procedure', 'impure', 'pure', 'component',
                'package'):
      names.add(toks[w].text)  # the designator alone
    else:
      names.update(t.text for t in toks[w:stop] if t.kind == 'id')
    if kind == 'type' and stop < last and toks[stop].text == 'is' and \
        toks[stop + 1].text == '(':
      close = match_paren(toks, stop + 1)
      names.update(t.text for t in toks[stop + 1:close] if t.kind == 'id')
    body = {t.text for t in toks[first:last]}
    movable = kind in MOVABLE + SUBPROGRAMS and \
        not body & {'access', 'file', 'protected', 'generic', 'new'}
    if kind == 'use':
      names = set()
    items.append(Item(kind, names, first, last, movable))
    j = head
  return items


def refs(toks, a, b):
  """Identifiers referenced in toks[a:b] (not selected or attribute names)."""
  return {toks[k].text for k in range(a, b) if toks[k].kind == 'id' and
          toks[k - 1].text not in ('.', "'")}


def hoist(toks, sig, items, generics, arch_uses, why=None,
          predefined=frozenset(), generic_consts=None):
  """The declarations to move into a package so that the signal's subtype and
  initial value can be written in the port clause, or None when they cannot
  all move (the reason in why[0] when `why` is a list).  A generic a moved
  declaration reads moves as a constant of its default value when it is in
  `generic_consts` ({name: Item of kind 'generic'}): the top's generics
  keep their defaults."""
  def fail(reason):
    if why is not None:
      why.append(reason)
    return None

  by_name = {}
  for it in items:
    for n in it.names:
      by_name.setdefault(n, []).append(it)
  # (name, referenced from a declaration that moves): the port clause sees
  # the generics, a package does not
  need = [(n, False) for n in sorted(refs(toks, sig.colon + 1, sig.semi),
                                     reverse=True)]
  moved = []
  seen = set()
  while need:
    n, in_pkg = need.pop()
    if (n, in_pkg) in seen:
      continue
    seen.add((n, in_pkg))
    if n in generics:
      if in_pkg:
        it = (generic_consts or {}).get(n)
        if it is None:
          return fail('type reads a generic')
        if it not in moved:
          moved.append(it)
          # a generic's subtype and default name only std names and other
          # generics: it is written first in the package
          for x in sorted(it.reads, reverse=True):
            if x in by_name:
              return fail('type reads a generic')
            need.append((x, True))
      continue
    its = by_name.get(n)
    if its is None:
      if arch_uses and n not in STD_NAMES:
        return fail('name from an architecture use clause')
      continue
    # a subprogram moves with every overload and its separate declaration;
    # any other name is the first declaration of it (as before)
    if its[0].kind not in SUBPROGRAMS:
      its = its[:1]
    elif any(it.kind not in SUBPROGRAMS for it in its):
      return fail('subprogram name also declares something else')
    for it in its:
      if not it.movable:
        return fail(f'needs a {it.kind} declaration that cannot move')
      if it.names & predefined:
        # declared locally it hides std.standard's; made visible by a use
        # clause it would conflict with it (VHDL-2008 boolean_vector, ...)
        return fail('declaration of a predefined name')
      if it not in moved:
        moved.append(it)
        r = refs(toks, it.first + 1, it.last) - it.names
        if it.kind in SUBPROGRAMS or (it.kind == 'type' and any(
            toks[k].text == 'record' for k in range(it.first, it.last))):
          # its parameters and locals, or a record's element names, are
          # declarations, not references
          r -= subprogram_locals(toks, it.first, it.last)
        need.extend((x, True) for x in sorted(r, reverse=True))
  subs = [it for it in moved if it.kind in SUBPROGRAMS]
  if subs:
    sub_names = set().union(*(it.names for it in subs))
    # a package declaration that CALLS one of its own subprograms is
    # elaborated before the subprogram's body: an elaboration error.  A
    # resolution function in a subtype indication is not a call.
    for it in moved:
      if it.kind in SUBPROGRAMS:
        continue
      for k in range(it.first + 1, it.last):
        if toks[k].kind == 'id' and toks[k].text in sub_names and \
            toks[k - 1].text not in ('.', "'") and \
            toks[k + 1].kind != 'id':
          return fail('a moved declaration calls a moved subprogram')
    for n in sub_names:
      grp = [it for it in subs if n in it.names]
      bodies = [it for it in grp if subprogram_is(toks, it) is not None]
      specs = len(grp) - len(bodies)
      if specs and specs != len(bodies):
        return fail('subprogram declarations and bodies do not pair')
  return moved


def package_edits(src, toks, top, e, moved, extra=''):
  """The edits (start, end, text) that move the declarations `moved` (hoist)
  into a package <top>_cob_pkg written before the top entity, which uses
  it.  `extra` is a context clause to repeat in front of each unit."""
  def text(a, b):
    return src[toks[a].start:toks[b].end]

  edits = []
  pkg = f'{top}_cob_pkg'
  moved.sort(key=lambda it: it.first)
  for it in moved:
    if it.kind == 'generic':
      continue
    edits.append((toks[it.first].start, toks[it.last].end,
                   f'-- moved to package {pkg}'))
  ctx = context_start(toks, e)
  context = src[toks[ctx].start:toks[e].start] if ctx < e else ''
  spec, bodies = [], []
  has_decl = {n for it in moved if it.kind in SUBPROGRAMS and
              subprogram_is(toks, it) is None for n in it.names}
  for it in moved:
    if it.kind == 'generic':
      spec.append('  ' + it.text)
      continue
    is_ = subprogram_is(toks, it) if it.kind in SUBPROGRAMS else None
    if is_ is None:
      spec.append('  ' + text(it.first, it.last))
      continue
    if not it.names & has_decl:
      spec.append('  ' + text(it.first, is_ - 1) + ';')
    bodies.append('  ' + text(it.first, it.last))
  body = '\n'.join(spec)
  package = (f'{extra}{context}package {pkg} is\n{body}\n'
             f'end package {pkg};\n\n')
  if bodies:
    package += (f'{extra}{context}package body {pkg} is\n' +
                '\n'.join(bodies) + f'\nend package body {pkg};\n\n')
  use = f'{extra}use work.{pkg}.all;\n'
  if ctx == e:  # one insertion, in this order
    edits.append((toks[e].start, toks[e].start, package + use))
  else:
    edits.append((toks[ctx].start, toks[ctx].start, package))
    edits.append((toks[e].start, toks[e].start, use))
  return edits


GenericConst = collections.namedtuple('GenericConst',
                                      'kind names first last movable text '
                                      'reads')


def top_generic_consts(src, toks, generic):
  """{generic: GenericConst} of the top's constant generics with a default:
  `constant N : integer := 8;`, to declare in the generated package."""
  out = {}
  if generic is None:
    return out
  for pos, (a, b) in enumerate(split_depth0(toks, generic[0] + 2,
                                            generic[1])):
    k = a + 1 if toks[a].text == 'constant' else a
    colon = skip_to(toks, k, (':',), stop=())
    init = skip_to(toks, k, (':=',), stop=())
    if colon is None or init is None or not colon < init < b:
      continue
    st = colon + 1 + (toks[colon + 1].text == 'in')
    if toks[st].text in ('type', 'function', 'procedure', 'package') or \
        any(t.kind != 'id' and t.text != ',' for t in toks[k:colon]):
      continue
    subtype = src[toks[st].start:toks[init - 1].end]
    default = src[toks[init + 1].start:toks[b - 1].end]
    reads = refs(toks, st, b)
    for n in range(k, colon):
      if toks[n].kind != 'id':
        continue
      name = src[toks[n].start:toks[n].end]
      out[toks[n].text] = GenericConst(
          'generic', {toks[n].text}, -100000 + pos, -100000 + pos, True,
          f'constant {name} : {subtype} := {default};  -- the generic\'s '
          'default', reads - {toks[n].text})
  return out


def subprogram_is(toks, it):
  """Index of the `is` that opens a subprogram item's body, or None for a
  declaration alone."""
  j = skip_to(toks, it.first, ('is',))
  return j if j is not None and j < it.last else None


def subprogram_locals(toks, a, b):
  """Names declared inside a subprogram toks[a:b]: its parameters, its
  declarations and its loop parameters.  They shadow the enclosing names."""
  out = set()
  for k in range(a + 1, b):
    t = toks[k].text
    if t == ':' and toks[k - 1].kind == 'id':
      j = k - 1
      while j > a and toks[j].kind == 'id':
        out.add(toks[j].text)
        if toks[j - 1].text != ',':
          break
        j -= 2
    elif t in ('type', 'subtype', 'alias', 'function', 'procedure') and \
        toks[k + 1].kind == 'id':
      out.add(toks[k + 1].text)
    elif t == 'for' and toks[k + 1].kind == 'id' and \
        toks[k + 2].text == 'in':
      out.add(toks[k + 1].text)
  return out


# the types of std.standard (VHDL-2008), always visible, and those of the
# IEEE packages, visible where the file uses them
PREDEFINED = {
    'boolean', 'bit', 'character', 'severity_level', 'integer', 'real',
    'time', 'delay_length', 'natural', 'positive', 'string',
    'boolean_vector', 'bit_vector', 'integer_vector', 'real_vector',
    'time_vector', 'file_open_kind', 'file_open_status', 'file_open_state',
    'file_origin_kind'}
IEEE_PREDEFINED = {'std_logic', 'std_ulogic', 'std_logic_vector',
                   'std_ulogic_vector', 'signed', 'unsigned'}


VECTORS = {'std_logic_vector', 'std_ulogic_vector', 'bit_vector', 'unsigned',
           'signed', 'string', 'boolean_vector', 'integer_vector'}


def is_array_type(toks, name, items, depth=0):
  """Is `name` an array type (one of the standard vectors, or declared here
  as an array, directly or through a subtype)?"""
  if name in VECTORS:
    return True
  if depth > 8:
    return False
  for it in items:
    if name in it.names and it.kind in ('type', 'subtype'):
      body = [t.text for t in toks[it.first:it.last]]
      if 'array' in body:
        return True
      if it.kind == 'subtype':
        is_ = skip_to(toks, it.first, ('is',))
        if is_ is not None:
          return is_array_type(toks, toks[is_ + 1].text, items, depth + 1)
  return False


def is_memory(toks, sig, items):
  """An array of vectors (a RAM / ROM / register file): exposing it as a port
  would turn the memory into registers and defeat the memory inference the
  case is there for.  It stays internal."""
  k = sig.colon + 1
  while toks[k + 1].text == '.' and toks[k + 2].kind == 'id':  # pkg.type
    k += 2
  name = toks[k].text
  for it in items:
    if name in it.names and it.kind in ('type', 'subtype'):
      body = toks[it.first:it.last]
      texts = [t.text for t in body]
      if 'array' not in texts:
        # a subtype of an array type
        is_ = skip_to(toks, it.first, ('is',))
        if it.kind == 'subtype' and is_ is not None:
          return is_memory(toks, sig._replace(colon=is_), items)
        return False
      of = max(i for i, t in enumerate(texts) if t == 'of')
      elem = body[of + 1] if of + 1 < len(body) else None
      if elem is None:
        return False
      return (elem.text == 'array' or
              any(t.text == '(' for t in body[of + 1:]) or
              is_array_type(toks, elem.text, items))
  return False


def context_start(toks, e):
  """Index of the first token of the context clause before toks[e]."""
  start = e
  k = e - 1
  while k >= 0 and toks[k].text == ';':
    j = k - 1
    while j >= 0 and toks[j].text != ';':
      j -= 1
    if toks[j + 1].text not in ('library', 'use', 'context'):
      break
    start = j + 1
    k = j
  return start


def variant(src, top, why=None, other_units=None, other_procs=None,
            last_arch=False, foreign_ids=frozenset()):
  """(new source, {signal: mode}) or raise Unsure / return None when the
  case has nothing to expose.  `why`, a Counter, collects the reason each
  signal is left internal.  `other_units` are the port modes of the units
  of the case's other files (case_units), `other_procs` the formals of
  their procedures.  `foreign_ids` are the identifiers of the top's
  architectures in the case's other files (arch_file_of)."""
  why = collections.Counter() if why is None else why
  toks = tokenize(src)
  ents = entities(toks)
  if top not in ents:
    raise Unsure('top entity not found')
  e = ents[top]
  generic, port, edecl, eend = entity_parts(toks, e)
  archs = architectures(toks, top)
  if not archs:
    raise Unsure('no architecture in the same file')
  # with `last_arch` (no other file of the case has an architecture of the
  # top), the top binds the LAST one of the file, the most recently analyzed
  # (GHDL and Surelog alike); the others stay and must not name a signal
  # that becomes a port
  if len(archs) > 1 and not last_arch:
    raise Unsure('several architectures')
  dstart, begin, aend = arch_parts(toks, archs[-1])
  other_arch_ids = set(foreign_ids)
  for a in archs[:-1]:
    other_arch_ids |= {t.text for t in toks[a:find_end(toks, a + 1)]
                       if t.kind == 'id'}
  # A case that needs simulation time runs under -synth (variant_line):
  # the processes it drops neither drive nor read, so what only a stimulus
  # drives is controllable.  What it keeps must not need time itself.
  skip = []
  if is_timed(toks, begin, aend, dstart):
    skip = dropped_processes(toks, begin, aend)
    if timed_outside(toks, begin, aend, skip):
      return None, 'timed'
  sigs = signal_decls(toks, dstart, begin)
  if not sigs:
    return None, 'nosignal'
  _, arch_uses = declared_names(toks, dstart, begin)
  # the entity's statement part, past the bodies of its declarations
  ebegin = edecl
  while ebegin < eend and toks[ebegin].text != 'begin':
    if opener(toks, ebegin):
      ebegin = find_end(toks, ebegin + 1)
    ebegin += 1
  items = decl_items(toks, edecl, ebegin) + decl_items(toks, dstart, begin)
  generics = set(port_modes(toks, generic)) if generic is not None else set()
  generic_consts = top_generic_consts(src, toks, generic)
  # Surelog does not take a port whose subtype names a generic TYPE or reads
  # another port (`std_logic_vector(d'range)`): those signals stay inside
  blocked = set(port_modes(toks, port)) if port is not None else set()
  if generic is not None:
    blocked |= {toks[k + 1].text for k in range(generic[0], generic[1])
                if toks[k].text == 'type'}
  # an attribute specification must stay with the declaration it names
  attributed = set()
  for it in items:
    if it.kind == 'attribute':
      of = skip_to(toks, it.first, ('of',))
      if of is not None and of < it.last:
        attributed.add(toks[of + 1].text)
        colon = skip_to(toks, of, (':',))
        if colon is not None and colon < it.last:
          attributed |= {toks[k].text for k in range(of + 1, colon)
                         if toks[k].kind == 'id'}
  # `attribute a of s : signal is V;` can follow s to the entity when V
  # reads only standard names and a's declaration can move to the package
  # (or is not the architecture's)
  local = {}
  for it in items:  # declarations, not attribute specifications
    if not (it.kind == 'attribute' and toks[it.first + 2].text == 'of'):
      for n in it.names:
        local.setdefault(n, it)
  sig_specs = {}
  all_sig_names = {n for sg in signal_decls(toks, dstart, begin)
                   for n in sg.names}
  for it in decl_items(toks, dstart, begin):
    of = skip_to(toks, it.first, ('of',))
    if it.kind != 'attribute' or of is None or of > it.last:
      continue
    colon = skip_to(toks, of, (':',))
    is_ = skip_to(toks, of, ('is',))
    if colon is None or is_ is None or not colon < is_ < it.last:
      continue
    names = {toks[k].text for k in range(of + 1, colon)
             if toks[k].kind == 'id'}
    adecl = local.get(toks[it.first + 1].text)
    if adecl is not None and adecl.first < eend:
      adecl = None  # the entity's own: visible there already
    ok = toks[colon + 1].text == 'signal' and colon + 2 == is_ and \
        not refs(toks, is_ + 1, it.last) - STD_NAMES - {'true', 'false'} and \
        (adecl is None and not arch_uses or adecl is not None and
         adecl.kind == 'attribute' and
         not refs(toks, adecl.first + 2, adecl.last) - STD_NAMES -
         adecl.names)
    if names & {'others', 'all'} and toks[colon + 1].text == 'signal':
      # it names every signal not named before: a port moves out of it
      for n in all_sig_names:
        sig_specs.setdefault(n, []).append((it, names, False))
    for n in names:
      sig_specs.setdefault(n, []).append((it, names, adecl if ok else False))
  # every type of the file, packages included (`local_pkg.memory`)
  file_types = list(items)
  for j in range(len(toks) - 2):
    if toks[j].text in ('type', 'subtype') and toks[j + 2].text == 'is':
      file_types += decl_items(toks, j, len(toks), limit=1)
  units = dict(other_units or {})
  units.update(unit_port_modes(toks))
  all_names = [n for s in sigs for n in s.names]
  predefined = PREDEFINED | (IEEE_PREDEFINED if any(
      t.text == 'ieee' for t in toks) else set())
  mode_why = {}
  procs = merge_formals(other_procs or {}, procedure_formals(toks))
  if any(t.text == 'textio' for t in toks):
    # unless the case declares a procedure of the same name
    procs = dict(TEXTIO_FORMALS, **procs)
  aliases = signal_aliases(toks, dstart, aend, set(all_names))
  modes = classify(toks, begin, aend, all_names + list(aliases), units, skip,
                   mode_why, procs)
  # what is done through an alias is done to the signals it names
  for a, targets in aliases.items():
    for n in targets:
      if modes[a] == 'out' and modes[n] is not None:
        modes[n] = 'out'
      elif modes[a] is None and mode_why.get(a) != 'unused':
        modes[n] = None
        mode_why[n] = 'aliased'
      elif modes[a] == 'in' and modes[n] is None and \
          mode_why.get(n) == 'unused':
        modes[n] = 'in'
        del mode_why[n]
  exposed = {}
  moved = []
  for s in sigs:
    if not any(modes.get(n) for n in s.names):
      for n in s.names:
        why[mode_why.get(n, 'unused')] += 1
      continue
    # a guarded signal (`register`, `bus`): a port cannot be a register
    if refs(toks, s.colon + 1, s.semi) & {'register', 'bus'}:
      why['guarded signal'] += len(s.names)
      continue
    # -synth drops a real or time object: it cannot be a port
    if skip and refs(toks, s.colon + 1, s.semi) & {'real', 'time',
                                                    'delay_length'}:
      why['real / time under -synth'] += len(s.names)
      continue
    if refs(toks, s.colon + 1, s.semi) & blocked:
      why['type reads a port or a generic type'] += len(s.names)
      continue
    if is_memory(toks, s, file_types):
      why['memory'] += len(s.names)
      continue
    reason = []
    need = hoist(toks, s, items, generics | blocked, arch_uses, reason,
                 predefined, generic_consts)
    if need is None:
      why['hoist: ' + reason[0]] += len(s.names)
      continue
    if any(it.names & attributed for it in need):
      why['type has an attribute'] += len(s.names)
      continue
    for it in need:
      if it not in moved:
        moved.append(it)
    for n in s.names:
      if modes.get(n) and n in other_arch_ids:
        why['named in another architecture'] += 1
      elif modes.get(n) and (n in attributed or n in sig_specs) and (
          n not in sig_specs or any(
          a is False for _, _, a in sig_specs[n])):
        # an attribute specification of a port belongs to the entity
        why['attribute specification'] += 1
      elif modes.get(n):
        exposed[n] = modes[n]
  # a specification moves only with every signal it names
  changed = True
  while changed:
    changed = False
    for n in list(exposed):
      if any(names - set(exposed) for _, names, _ in sig_specs.get(n, ())):
        del exposed[n]
        why['attribute specification'] += 1
        changed = True
  specs = []
  for n in exposed:
    for it, _, adecl in sig_specs.get(n, ()):
      if it not in specs:
        specs.append(it)
      if adecl is not None and adecl not in moved:
        moved.append(adecl)
  if not exposed:
    return None, 'nothing'

  edits = []  # (start, end, text) on the source
  # What -synth would drop is removed: it may drive what is now an input.
  for a, b in skip:
    edits.append((toks[a].start, toks[b].end,
                  '-- removed: not synthesizable (simulation stimulus)'))

  def text(a, b):
    return src[toks[a].start:toks[b].end]

  decls = []
  for s in sigs:
    keep = [n for n in s.names if n not in exposed]
    gone = [n for n in s.names if n in exposed]
    subtype = text(s.colon + 1, (s.init if s.init is not None else s.semi) - 1)
    init = '' if s.init is None else ' := ' + text(s.init + 1, s.semi - 1)
    for n in gone:
      # original spelling of the name
      for k in range(s.first + 1, s.colon):
        if toks[k].text == n:
          decls.append(f'{src[toks[k].start:toks[k].end]} : {exposed[n]} '
                       f'{subtype}{init}')
          break
    if not gone:
      continue
    if keep:
      names = ', '.join(src[toks[k].start:toks[k].end]
                        for k in range(s.first + 1, s.colon)
                        if toks[k].kind == 'id' and toks[k].text in keep)
      edits.append((toks[s.first + 1].start, toks[s.colon].start,
                    names + ' '))
    else:
      edits.append((toks[s.first].start, toks[s.semi].end,
                    '-- moved to the port clause'))
  # The context clause of an architecture written after its entity: the
  # port clause, which now names its types, needs it too.
  actx = context_start(toks, archs[-1])
  extra = src[toks[actx].start:toks[archs[-1]].start] \
      if eend < actx < archs[-1] else ''
  if moved:
    edits += package_edits(src, toks, top, e, moved, extra)
  elif extra:
    edits.append((toks[e].start, toks[e].start, extra))
  for it in sorted(specs, key=lambda it: it.first):
    edits.append((toks[it.first].start, toks[it.last].end,
                   '-- moved to the entity'))
    # at the end of the entity's declarative part, after what it declares
    edits.append((toks[ebegin].start, toks[ebegin].start,
                  '  ' + text(it.first, it.last) + '\n'))
  if port is not None:
    last = toks[port[1] - 1].end
    edits.append((last, last, ';\n    ' + ';\n    '.join(decls)))
  else:
    at = toks[generic[1] + 1].end if generic is not None else toks[e + 2].end
    edits.append((at, at, '\n  port (\n    ' + ';\n    '.join(decls) +
                  ');'))
  out = src
  for a, b, t in sorted(edits, key=lambda x: x[0], reverse=True):
    out = out[:a] + t + out[b:]
  header = ('-- Generated by scripts/gen_vhdl_cob.py from the upstream file of '
            'the same name:\n-- the signals of the top architecture are ports '
            'of the entity, so that\n-- the design is controllable (in) and '
            'observable (out).  Do not edit.\n')
  return header + out, exposed



# ------------------------------------------------------ self-checking cases
#
# Most port-less cases are SELF-CHECKS: one-shot processes that compute on
# constants and variables, assert the results and stop with `wait;`.  Their
# only effect is the assertion, so a synthesized netlist keeps nothing.  The
# check variant makes each assertion observable: the process becomes
# `process (all)` without its final `wait;` (it still runs once, at time 0),
# and each `assert C` -- or `report ... severity error/failure` -- also
# drives an `out boolean` port check_<n> that is TRUE when the check passes.
# A correct netlist therefore has every check port constant TRUE.  A single
# top-level `wait for T;` in a process that touches no signal (nor `now`)
# is removed too: nothing it could observe changes across it.  When GHDL
# does not synthesize the variant, it is tried again with each variable of
# the check processes assigned its initial value first thing in the body
# (the process runs once either way; synthesis then infers no latch).  A
# case whose signals cannot be exposed (unsure) is still tried as one.


def _label_start(toks, j):
  """j, or the start of the label in front of the statement at j."""
  if toks[j - 1].text == ':' and toks[j - 2].kind == 'id':
    return j - 2
  return j


def statement_depth0(toks, pbegin, pend, w):
  """Is the statement at w one of the top-level statements of the process
  body toks[pbegin:pend] (not inside an if, a case or a loop)?"""
  k = pbegin + 1
  while k < w:
    if opener(toks, k):
      e = find_end(toks, k + 1)
      if e > w:
        return False
      k = e
    k += 1
  return True


def variable_reinit(src, toks, j, pbegin):
  """`v := init;` for each variable of the process at j declared with an
  initial value, in declaration order."""
  out = []
  k = j + 1
  while k < pbegin:
    if opener(toks, k):
      k = find_end(toks, k + 1) + 1
      continue
    if toks[k].text == 'variable' and toks[k - 1].text != 'shared':
      semi = skip_to(toks, k, (';',), stop=())
      colon = skip_to(toks, k, (':',))
      init = skip_to(toks, k, (':=',))
      if semi is not None and colon is not None and init is not None and \
          colon < init < semi:
        val = src[toks[init + 1].start:toks[semi - 1].end]
        out += [f'{src[toks[n].start:toks[n].end]} := {val};'
                for n in range(k + 1, colon) if toks[n].kind == 'id']
      k = semi if semi is not None else k
    k += 1
  return ' ' + ' '.join(out) if out else ''


def block_signal_names(toks, begin, end):
  """The signals the blocks of a statement part toks[begin:end] declare,
  their ports included.  The self-check and result variants also rewrite
  the processes and assertions of a block (never of a generate: a for
  generate would drive one port from each of its copies), and must know
  what is a signal there."""
  names = set()
  for j in range(begin + 1, end):
    if toks[j].text != 'block' or not opener(toks, j):
      continue
    bend = find_end(toks, j + 1)
    k = j + 1
    while k < bend and toks[k].text != 'begin':
      if toks[k].text == 'port' and toks[k + 1].text == '(':
        names |= set(port_modes(toks, (k, match_paren(toks, k + 1))))
      if opener(toks, k):
        k = find_end(toks, k + 1)
      k += 1
    names |= {n for sg in signal_decls(toks, j + 1, k) for n in sg.names}
  return names


def waiting_procedures(toks):
  """The procedures of the file that wait: a process with a sensitivity
  list cannot call them."""
  waiting = set()
  for k in range(1, len(toks) - 1):
    if toks[k].text == 'procedure' and opener(toks, k):
      pe = find_end(toks, k + 1)
      if any(toks[x].text == 'wait' for x in range(k, pe)):
        waiting.add(toks[k + 1].text)
  return waiting


def check_variant(src, toks, top, drop=frozenset(), reinit=False,
                  once=False, settle=False, bare=False):
  """(new source, {port: 'out'}) of the self-check variant, or None.  The
  checks named in `drop` are left as they are.  With `reinit`, each
  variable of a check process with an initial value is also assigned it
  first thing in the body: the process runs once either way, and synthesis
  then sees no state (a variable conditionally assigned after its
  declaration's value is otherwise a latch).  With `settle`, a check
  process's single leading `wait for T;` is removed even when the process
  reads signals: its check ports then hold the value the checks have once
  the design has settled (configured tops, whose components have delays a
  netlist does not).  With `bare`, no header is written."""
  ents = entities(toks)
  e = ents[top]
  generic, port, edecl, eend = entity_parts(toks, e)
  archs = architectures(toks, top)
  if len(archs) != 1:
    return None
  dstart, begin, aend = arch_parts(toks, archs[0])
  ids = {t.text for t in toks if t.kind == 'id'}
  sig_names = {n for sg in signal_decls(toks, dstart, begin) for n in sg.names}
  sig_names |= block_signal_names(toks, begin, aend)
  if port is not None:
    sig_names |= set(port_modes(toks, port))
  waiting = waiting_procedures(toks)
  counter = [0]

  def fresh():
    while True:
      counter[0] += 1
      n = f'check_{counter[0]}'
      if n not in ids:
        return n

  edits, ports = [], []
  # VHDL-93 has no `process (all)`: with `once`, the process is sensitive
  # to a signal of its own nothing drives, which runs it once at time 0
  # as the removed `wait;` did
  sensitivity = 'all'
  if once:
    sensitivity = 'cob_once'
    while sensitivity in ids:
      sensitivity += '_x'

  def assert_parts(j, semi):
    rep = skip_to(toks, j + 1, ('report', 'severity'), stop=(';',))
    cond_end = rep if rep is not None else semi
    sev = skip_to(toks, j + 1, ('severity',), stop=(';',))
    severity = toks[sev + 1].text if sev is not None else 'error'
    return src[toks[j + 1].start:toks[cond_end - 1].end], severity

  j = begin + 1
  while j < aend:
    t = toks[j]
    if t.text == 'process' and opener(toks, j):
      pend = find_end(toks, j + 1)
      k = j + 1
      if toks[k].text == '(':
        j = pend + 1
        continue
      if toks[k].text == 'is':
        k += 1
      # the process's own begin, past its declarations
      pbegin = None
      while k < pend:
        if toks[k].text == 'begin':
          pbegin = k
          break
        if opener(toks, k):
          k = find_end(toks, k + 1)
        k += 1
      waits = [x for x in range(j, pend) if toks[x].text == 'wait']
      # a `wait for T;` among the top-level statements of a process that
      # touches no signal and not `now` is invisible to it: the variables
      # hold their values across it (VESTs: checks, `wait for 5 ns;`, the
      # final report, `wait;`)
      delay = None
      if len(waits) == 2 and pbegin is not None and \
          toks[waits[0] + 1].text == 'for' and \
          toks[waits[0] - 1].text in (';', 'begin') and \
          not any((toks[x].text in sig_names and not settle) or
                  toks[x].text == 'now' for x in range(j, pend)):
        semi = skip_to(toks, waits[0], (';',), stop=())
        if semi is not None and not {t.text for t in toks[waits[0]:semi]} & \
            {'on', 'until'} and statement_depth0(toks, pbegin, pend,
                                                 waits[0]):
          delay = (waits[0], semi)
          waits = waits[1:]
      if pbegin is None or waits != [pend - 2] or \
          toks[pend - 1].text != ';' or \
          toks[pend - 3].text not in (';', 'begin') or \
          any(toks[x].text in waiting for x in range(pbegin, pend)):
        j = pend + 1
        continue
      mine = []
      for st in statement_starts(toks, pbegin, pend):
        w = toks[st].text
        semi = skip_to(toks, st, (';',), stop=())
        if w == 'assert':
          cond, severity = assert_parts(st, semi)
          if severity == 'note':
            continue
          n = fresh()
          if n in drop:
            continue
          edits.append((toks[_label_start(toks, st)].start,
                        f'if not ({cond}) then {n} <= false; end if; '))
        elif w == 'report':
          sev = skip_to(toks, st, ('severity',), stop=(';',))
          if sev is None or toks[sev + 1].text not in ('error', 'failure'):
            continue
          n = fresh()
          if n in drop:
            continue
          edits.append((toks[_label_start(toks, st)].start,
                        f'{n} <= false; '))
        else:
          continue
        mine.append(n)
      if mine:
        edits.append((toks[j].end, f' ({sensitivity})'))
        edits.append((toks[pbegin].end, '\n    ' + ' '.join(
            f'{n} <= true;' for n in mine) + (
                variable_reinit(src, toks, j, pbegin) if reinit else '')))
        edits.append((toks[pend - 2].start, '-- (wait; removed) ', 
                      toks[pend - 1].end))
        if delay is not None:
          edits.append((toks[delay[0]].start, '-- (wait for removed) ',
                        toks[delay[1]].end))
        ports += mine
      j = pend + 1
      continue
    if t.text == 'assert' and toks[j - 1].text in (';', 'begin', ':',
                                                     'postponed'):
      semi = skip_to(toks, j, (';',), stop=())
      cond, severity = assert_parts(j, semi)
      if severity != 'note':
        n = fresh()
        if n in drop:
          j = semi + 1
          continue
        at = j - 1 if toks[j - 1].text == 'postponed' else j
        edits.append((toks[_label_start(toks, at)].start,
                      f'{n} <= true when {cond} else false; '))
        ports.append(n)
      j = semi + 1
      continue
    if opener(toks, j) and toks[j].text != 'block':
      j = find_end(toks, j + 1)
    j += 1
  if not ports:
    return None
  if once:
    edits.append((toks[begin].start,
                  f'signal {sensitivity} : boolean := true;\n'))
  decls = [f'{n} : out boolean' for n in ports]
  if port is not None:
    at = toks[port[1] - 1].end
    edits.append((at, ';\n    ' + ';\n    '.join(decls)))
  else:
    at = toks[generic[1] + 1].end if generic is not None else toks[e + 2].end
    edits.append((at, '\n  port (\n    ' + ';\n    '.join(decls) + ');'))
  out = src
  for ed in sorted(edits, key=lambda x: x[0], reverse=True):
    a, text = ed[0], ed[1]
    b = ed[2] if len(ed) > 2 else a
    out = out[:a] + text + out[b:]
  if bare:
    return out, {n: 'out' for n in ports}
  header = ('-- Generated by scripts/gen_vhdl_cob.py from the upstream file of '
            'the same name:\n-- each self-check of the top architecture also '
            'drives an out port check_<n>,\n-- TRUE when the check passes, so '
            'that a netlist keeps them.  Do not edit.\n')
  if reinit:
    header += ('-- Each variable of a check process is also assigned its '
               'initial value first\n-- thing (the process runs once): '
               'synthesis then sees no latch.\n')
  if once:
    header += ('-- Its processes are sensitive to {0}, a signal nothing '
               'drives\n-- (VHDL-93 has no process (all)), so they run '
               'once.\n'.format(sensitivity))
  return header + out, {n: 'out' for n in ports}


# ------------------------------------------------------------ result cases
#
# A port-less case with no signal and no check often still computes: a
# one-shot process (it ends with its only `wait;`) runs loops, calls and
# assignments on its variables, and a synthesized netlist keeps nothing of
# it.  The result variant makes the computation observable: the process
# becomes `process (all)` without its final `wait;`, exactly as in the
# self-check variant, and copies each of its variables of a standard scalar
# or constrained vector type, just before that `wait;`, onto an out port
# <var>_result of the same subtype.  Only a process that reads and writes
# no signal is changed: `process (all)` then runs it once, at time 0, as
# the `wait;` did.

RESULT_TYPES = {'integer', 'natural', 'positive', 'boolean', 'bit',
                'character'}
RESULT_VECTORS = {'bit_vector', 'string'}
IEEE_RESULT_TYPES = {'std_logic_1164': ({'std_logic', 'std_ulogic'},
                                        {'std_logic_vector',
                                         'std_ulogic_vector'}),
                     'numeric_std': (set(), {'unsigned', 'signed'}),
                     'numeric_bit': (set(), {'unsigned', 'signed'})}
RESULT_CONSTRAINT = {'(', ')', 'to', 'downto', 'range', '-', '+'}


def result_types(toks, e):
  """(scalar type marks, vector type marks) a port of the entity at e can
  carry: std.standard's and what its context clause makes visible (not the
  use clauses of the architecture), less any the file declares again (a
  local `bit_vector` is not the standard one)."""
  scalars, vectors = set(RESULT_TYPES), set(RESULT_VECTORS)
  ctx = {t.text for t in toks[context_start(toks, e):e]}
  for pkg, (sc, vec) in IEEE_RESULT_TYPES.items():
    if pkg in ctx:
      scalars |= sc
      vectors |= vec
  if 'numeric_std' in ctx and 'numeric_bit' in ctx:
    vectors -= {'unsigned', 'signed'}
  redeclared = {toks[k + 1].text for k in range(len(toks) - 1)
                if toks[k].text in ('type', 'subtype')}
  return scalars - redeclared, vectors - redeclared


def result_subtype_ok(toks, a, b, scalars, vectors):
  """Is the subtype indication toks[a:b] one of the standard scalars,
  optionally with a literal range, or a standard vector with a literal
  index constraint?"""
  if a >= b:
    return False
  mark = toks[a].text
  rest = toks[a + 1:b]
  literal = all(t.kind == 'num' or t.text in RESULT_CONSTRAINT for t in rest)
  if mark in scalars:
    return literal and (not rest or rest[0].text == 'range')
  return mark in vectors and bool(rest) and rest[0].text == '(' and literal


def result_subtype_text(src, toks, a, b, scalars, vectors):
  """The port subtype of a variable or constant of subtype indication
  toks[a:b], or None: the indication itself when result_subtype_ok, or the
  indication of a subtype the file declares once (`subtype word is
  bit_vector(31 downto 0);`, in a process or an architecture the port
  clause does not see) when that one is."""
  if result_subtype_ok(toks, a, b, scalars, vectors):
    return src[toks[a].start:toks[b - 1].end]
  if b != a + 1 or toks[a].kind != 'id':
    return None
  mark = toks[a].text
  decls = [k for k in range(len(toks) - 2)
           if toks[k].text in ('type', 'subtype') and toks[k + 1].text == mark]
  if len(decls) != 1 or toks[decls[0]].text != 'subtype' or \
      toks[decls[0] + 2].text != 'is':
    return None
  semi = skip_to(toks, decls[0] + 3, (';',), stop=())
  if semi is None or not result_subtype_ok(toks, decls[0] + 3, semi, scalars,
                                           vectors):
    return None
  return src[toks[decls[0] + 3].start:toks[semi - 1].end]


def result_variant(src, toks, top, reinit=False, once=False,
                   hoist_types=True):
  """(new source, {port: 'out'}) of the result variant, or None.  With
  `reinit`, as in check_variant."""
  ents = entities(toks)
  if top not in ents:
    return None
  e = ents[top]
  generic, port, edecl, eend = entity_parts(toks, e)
  if port is not None:
    return None
  archs = architectures(toks, top)
  if len(archs) != 1:
    return None
  dstart, begin, aend = arch_parts(toks, archs[0])
  # the types visible at the entity: std.standard and what its context
  # clause makes visible (not the use clauses of the architecture)
  scalars, vectors = result_types(toks, e)
  ids = {t.text for t in toks if t.kind == 'id'}
  # a procedure that waits cannot be called from a process with a
  # sensitivity list
  waiting = waiting_procedures(toks)
  sig_names = {n for sg in signal_decls(toks, dstart, begin) for n in sg.names}
  sig_names |= block_signal_names(toks, begin, aend)
  sig_names |= waiting
  edits, ports = [], []
  # VHDL-93 has no `process (all)`: with `once`, the process is sensitive
  # to a signal of its own nothing drives, which runs it once at time 0
  # as the removed `wait;` did
  sensitivity = 'all'
  if once:
    sensitivity = 'cob_once'
    while sensitivity in ids:
      sensitivity += '_x'
  # A variable of a type the entity or the architecture declares (a
  # record, an enumeration, an array) gets a port of that type: the
  # declarations it needs move to a package the entity uses, as in the
  # classic variant (hoist).
  moved = []
  _, arch_uses = declared_names(toks, dstart, begin)
  ebegin = edecl
  while ebegin < eend and toks[ebegin].text != 'begin':
    if opener(toks, ebegin):
      ebegin = find_end(toks, ebegin + 1)
    ebegin += 1
  items = decl_items(toks, edecl, ebegin) + decl_items(toks, dstart, begin)
  generics = set(port_modes(toks, generic)) if generic is not None else set()
  generic_consts = top_generic_consts(src, toks, generic)
  if generic is not None:
    generics |= {toks[k + 1].text for k in range(generic[0], generic[1])
                 if toks[k].text == 'type'}
  predefined = PREDEFINED | (IEEE_PREDEFINED if any(
      t.text == 'ieee' for t in toks) else set())
  attributed = set()
  for it in items:
    if it.kind == 'attribute':
      of = skip_to(toks, it.first, ('of',))
      if of is not None and of < it.last:
        attributed.add(toks[of + 1].text)
  # the processes of a block see the block's declarations too: no hoist
  in_block = set()
  for b in range(begin + 1, aend):
    if toks[b].text == 'block' and opener(toks, b):
      in_block.update(range(b, find_end(toks, b + 1)))

  def hoisted(j, pbegin, colon, tend):
    """The port subtype of a variable of subtype indication
    toks[colon + 1:tend] in the process at j, its declarations moved, or
    None."""
    if j in in_block:
      return None
    used = refs(toks, colon + 1, tend)
    pitems = decl_items(toks, j + 1 + (toks[j + 1].text == 'is'), pbegin)
    local = set().union(*(it.names for it in pitems)) if pitems else set()
    # only an indication that names a declaration of the design (any other
    # is result_subtype_text's), and no real or time (-synth drops those)
    if used & {'real', 'time', 'delay_length'} or not used & local and \
        not any(used & it.names for it in items):
      return None
    sig = Signal((), None, tend, colon, None)
    # the process's own declarations come first: there they hide the
    # architecture's
    need = hoist(toks, sig, pitems + items, generics, arch_uses, None,
                 predefined, generic_consts)
    if need is None:
      return None
    # a declaration of the process moves only when nothing of the design
    # has its name: in the process it hid that, through the package's use
    # clause it would not
    outer = set().union(*(it.names for it in items)) if items else set()
    # nor a real, time or physical type anywhere in what moves
    for it in need:
      if it.kind == 'generic':
        continue
      body = toks[it.first:it.last]
      if refs(toks, it.first, it.last) & {'real', 'time', 'delay_length'} or \
          any(t.text == 'units' or t.kind == 'num' and '.' in t.text
              for t in body):
        return None
    mine = [it for it in need if it in pitems]
    if any(it.names & (outer | generics) for it in mine) or mine and any(
        it.kind == 'attribute' for it in pitems):
      return None
    if any(it.names & attributed for it in need):
      return None
    for it in need:
      if it not in moved:
        moved.append(it)
    return src[toks[colon + 1].start:toks[tend - 1].end]

  j = begin + 1
  while j < aend:
    if not (toks[j].text == 'process' and opener(toks, j)):
      if opener(toks, j) and toks[j].text != 'block':
        j = find_end(toks, j + 1)
      j += 1
      continue
    pend = find_end(toks, j + 1)
    k = j + 1
    if toks[k].text == '(':
      j = pend + 1
      continue
    if toks[k].text == 'is':
      k += 1
    pbegin = None
    while k < pend:
      if toks[k].text == 'begin':
        pbegin = k
        break
      if opener(toks, k):
        k = find_end(toks, k + 1)
      k += 1
    waits = [x for x in range(j, pend) if toks[x].text == 'wait']
    # a top-level `wait for T;` is invisible to a process that touches no
    # signal and not `now` (as in check_variant; the test below excludes
    # signals and `now` for every process changed here)
    delay = None
    if len(waits) == 2 and pbegin is not None and \
        toks[waits[0] + 1].text == 'for' and \
        toks[waits[0] - 1].text in (';', 'begin'):
      semi = skip_to(toks, waits[0], (';',), stop=())
      if semi is not None and not {t.text for t in toks[waits[0]:semi]} & \
          {'on', 'until'} and statement_depth0(toks, pbegin, pend, waits[0]):
        delay = (waits[0], semi)
        waits = waits[1:]
    if pbegin is None or waits != [pend - 2] or \
        toks[pend - 1].text != ';' or \
        toks[pend - 3].text not in (';', 'begin') or \
        any(toks[x].text in sig_names or toks[x].text in ('now', 'postponed')
            for x in range(j, pend)):
      j = pend + 1
      continue
    mine = []
    k = j + 1
    while k < pbegin:
      if opener(toks, k):
        k = find_end(toks, k + 1) + 1
        continue
      if toks[k].text != 'variable' or toks[k - 1].text == 'shared':
        k += 1
        continue
      semi = skip_to(toks, k, (';',), stop=())
      colon = skip_to(toks, k, (':',))
      if semi is None or colon is None or colon > semi:
        return None
      init = skip_to(toks, k, (':=',))
      tend = init if init is not None and init < semi else semi
      subtype = result_subtype_text(src, toks, colon + 1, tend, scalars,
                                    vectors)
      if subtype is None and hoist_types:
        subtype = hoisted(j, pbegin, colon, tend)
      if subtype is not None:
        for n in range(k + 1, colon):
          if toks[n].kind != 'id' or toks[n].text.startswith('\\'):
            continue
          name = src[toks[n].start:toks[n].end]
          pn = f'{name}_result'
          i = 1
          while pn.lower() in ids or pn.lower() in {p.lower() for p, _ in
                                                    ports}:
            i += 1
            pn = f'{name}_result{i}'
          mine.append((pn, name))
          ports.append((pn, subtype))
      k = semi + 1
    if mine:
      edits.append((toks[j].end, f' ({sensitivity})'))
      if reinit:
        edits.append((toks[pbegin].end,
                      variable_reinit(src, toks, j, pbegin)))
      edits.append((toks[pend - 2].start, ' '.join(
          f'{pn} <= {n};' for pn, n in mine) + ' -- (wait; removed) ',
          toks[pend - 1].end))
      if delay is not None:
        edits.append((toks[delay[0]].start, '-- (wait for removed) ',
                      toks[delay[1]].end))
    j = pend + 1
  if not ports:
    return None
  if once:
    edits.append((toks[begin].start,
                  f'signal {sensitivity} : boolean := true;\n'))
  decls = [f'{pn} : out {st}' for pn, st in ports]
  at = toks[generic[1] + 1].end if generic is not None else toks[e + 2].end
  edits.append((at, '\n  port (\n    ' + ';\n    '.join(decls) + ');'))
  if moved:
    # a context clause of the architecture's own is the package's too
    actx = context_start(toks, archs[0])
    extra = src[toks[actx].start:toks[archs[0]].start] \
        if eend < actx < archs[0] else ''
    edits += [(a, t, b) for a, b, t in
              package_edits(src, toks, top, e, moved, extra)]
  out = src
  for ed in sorted(edits, key=lambda x: x[0], reverse=True):
    a, text = ed[0], ed[1]
    b = ed[2] if len(ed) > 2 else a
    out = out[:a] + text + out[b:]
  header = ('-- Generated by scripts/gen_vhdl_cob.py from the upstream file of '
            'the same name:\n-- each variable of a one-shot process of the '
            'top architecture is copied,\n-- when the process ends, onto an '
            'out port <var>_result, so that a netlist\n-- keeps the '
            'computation.  Do not edit.\n')
  if moved:
    header += ('-- The declarations a port type needs moved to package '
               f'{top}_cob_pkg.\n')
  if reinit:
    header += ('-- Each variable of such a process is also assigned its '
               'initial value first\n-- thing (the process runs once): '
               'synthesis then sees no latch.\n')
  if once:
    header += ('-- Its processes are sensitive to {0}, a signal nothing '
               'drives\n-- (VHDL-93 has no process (all)), so they run '
               'once.\n'.format(sensitivity))
  return header + out, {pn: 'out' for pn, _ in ports}


# ---------------------------------------------------------- constant cases
#
# A port-less case with no signal, no check and no one-shot computation may
# still compute its CONSTANTS: an architecture constant is evaluated at
# elaboration (a function call, an aggregate, an attribute), and a netlist
# keeps none of it.  The constant variant copies each constant of the
# architecture's declarative part of a standard scalar or literally
# constrained vector type whose value is not a lone literal onto an out
# port <name>_value of the same subtype, by a concurrent assignment;
# nothing else changes.  As for the
# package users' constants, the value is the test: GHDL must analyze,
# synthesize and run the variant.


def constant_variant(src, toks, top):
  """(new source, {port: 'out'}) of the constant variant, or None."""
  ents = entities(toks)
  if top not in ents:
    return None
  e = ents[top]
  generic, port, edecl, eend = entity_parts(toks, e)
  if port is not None:
    return None
  archs = architectures(toks, top)
  if len(archs) != 1:
    return None
  dstart, begin, aend = arch_parts(toks, archs[0])
  scalars, vectors = result_types(toks, e)
  ids = {t.text for t in toks if t.kind == 'id'}
  ports = []  # (port, subtype text, constant)
  for it in decl_items(toks, dstart, begin):
    if it.kind != 'constant':
      continue
    colon = skip_to(toks, it.first, (':',))
    init = skip_to(toks, it.first, (':=',))
    if colon is None or init is None or not it.first < colon < init <= \
        it.last:
      continue
    # a literal value is no computation: nothing to observe
    value = toks[init + 1:it.last]
    if value and value[0].text in ('-', '+'):
      value = value[1:]
    if len(value) == 1 and (value[0].kind in ('num', 'str', 'chr') or
                            value[0].text in ('true', 'false')):
      continue
    subtype = result_subtype_text(src, toks, colon + 1, init, scalars,
                                  vectors)
    if subtype is None:
      continue
    for n in range(it.first + 1, colon):
      if toks[n].kind != 'id' or toks[n].text.startswith('\\'):
        continue
      name = src[toks[n].start:toks[n].end]
      pn = f'{name}_value'
      i = 1
      while pn.lower() in ids or pn.lower() in {q.lower() for q, _, _ in
                                                ports}:
        i += 1
        pn = f'{name}_value{i}'
      ports.append((pn, subtype, name))
  if not ports:
    return None
  edits = []
  decls = [f'{pn} : out {st}' for pn, st, _ in ports]
  at = toks[generic[1] + 1].end if generic is not None else toks[e + 2].end
  edits.append((at, '\n  port (\n    ' + ';\n    '.join(decls) + ');'))
  edits.append((toks[begin].end, '\n  ' + ' '.join(
      f'{pn} <= {n};' for pn, _, n in ports)))
  out = src
  for a, text in sorted(edits, key=lambda x: x[0], reverse=True):
    out = out[:a] + text + out[a:]
  header = ('-- Generated by scripts/gen_vhdl_cob.py from the upstream file of '
            'the same name:\n-- each constant of the top architecture is '
            'copied onto an out port\n-- <name>_value, so that a netlist '
            'keeps its value.  Do not edit.\n')
  return header + out, {pn: 'out' for pn, _, _ in ports}


# ------------------------------------------------- users of package-only cases
#
# A case that is nothing but a package (a function library, a type or
# constant collection) elaborates to no design at all.  For such a case the
# script writes a USER of the package: an entity whose ports drive each of
# the package's functions and procedures and observe their results, and
# observe its constants and pass its types through.  Every use is checked on
# its own with GHDL (analysis and synthesis); only the uses GHDL synthesizes
# are kept.

# scalar types, and how to constrain an unconstrained standard array type
SCALARS = {'bit', 'boolean', 'std_logic', 'std_ulogic', 'integer', 'natural',
           'positive', 'character', 'severity_level', 'file_open_kind',
           'file_open_status'}
UNCONSTRAINED = {
    'std_logic_vector': '(7 downto 0)', 'std_ulogic_vector': '(7 downto 0)',
    'bit_vector': '(7 downto 0)', 'unsigned': '(7 downto 0)',
    'signed': '(7 downto 0)', 'boolean_vector': '(0 to 7)',
    'integer_vector': '(0 to 3)', 'string': '(1 to 4)'}
INDEX_RANGE = {'natural': '(0 to 3)', 'integer': '(0 to 3)',
               'positive': '(1 to 4)'}

OPERATORS = {
    '"+"': 'plus', '"-"': 'minus', '"*"': 'mul', '"/"': 'div', '"**"': 'pow',
    '"&"': 'cat', '"="': 'eq', '"/="': 'ne', '"<"': 'lt', '"<="': 'le',
    '">"': 'gt', '">="': 'ge', '"?="': 'meq', '"?/="': 'mne', '"?<"': 'mlt',
    '"?<="': 'mle', '"?>"': 'mgt', '"?>="': 'mge', '"??"': 'cond'}
WORD_OPERATORS = {'and', 'or', 'nand', 'nor', 'xor', 'xnor', 'not', 'abs',
                  'mod', 'rem', 'sll', 'srl', 'sla', 'sra', 'rol', 'ror'}

Use = collections.namedtuple('Use', 'what ports body decls')


def packages(toks):
  """[(name, index of `package`, index of its `end`, generic?)] of the
  package declarations at the top level of a file."""
  out = []
  i = 0
  while i < len(toks) - 3:
    if (toks[i].text == 'package' and toks[i + 1].kind == 'id' and
        toks[i + 2].text == 'is' and toks[i + 3].text != 'new' and
        (i == 0 or toks[i - 1].text not in ('use', '.', ':', 'end'))):
      end = find_end(toks, i + 3)
      out.append((toks[i + 1].text, i, end, toks[i + 3].text == 'generic'))
      i = end
    elif opener(toks, i):
      i = find_end(toks, i + 1)
    i += 1
  return out


def split_depth0(toks, a, b, sep=';'):
  """Index ranges of toks[a:b] split at depth-0 `sep`."""
  out, depth, s = [], 0, a
  for k in range(a, b):
    t = toks[k].text
    if t == '(':
      depth += 1
    elif t == ')':
      depth -= 1
    elif t == sep and depth == 0:
      out.append((s, k))
      s = k + 1
  if s < b:
    out.append((s, b))
  return out


def interface_list(toks, a, b):
  """[(class, [names], mode, subtype (first, end), default?)] of an
  interface list toks[a:b]; None when an element is beyond this script."""
  out = []
  for s, e in split_depth0(toks, a, b):
    cls = None
    if toks[s].text in ('constant', 'signal', 'variable', 'file'):
      cls = toks[s].text
      s += 1
    colon = skip_to(toks, s, (':',), stop=())
    if colon is None or colon >= e:
      return None
    names = [t.text for t in toks[s:colon] if t.kind == 'id']
    if any(t.text not in names and t.text != ',' for t in toks[s:colon]):
      return None
    k = colon + 1
    mode = 'in'
    if toks[k].text in ('in', 'out', 'inout', 'buffer', 'linkage'):
      mode = toks[k].text
      k += 1
    init = skip_to(toks, k, (':=',), stop=())
    stop = init if init is not None and init < e else e
    if toks[k].text in ('type', 'function', 'procedure', 'package') or \
        any(t.text == 'bus' for t in toks[k:stop]):
      return None
    out.append((cls, names, mode, (k, stop), stop != e))
  return out


class Types:
  """The types and subtypes the packages of a case declare, and which of
  them a port can carry."""

  def __init__(self, toks_by_file):
    self.decls = {}  # name -> (toks, Item)
    for toks, items in toks_by_file:
      for it in items:
        if it.kind in ('type', 'subtype') and toks[it.first + 2].text == 'is':
          self.decls[toks[it.first + 1].text] = (toks, it)

  def mark(self, toks, a, b):
    """(index of the type mark, index after it) in a subtype indication."""
    k = a
    while k + 1 < b and toks[k].kind == 'id' and toks[k + 1].kind == 'id' \
        and toks[k + 1].text != 'range':  # a resolution function
      k += 1
    while k + 2 < b and toks[k + 1].text == '.' and toks[k + 2].kind == 'id':
      k += 2
    return k, k + 1

  def kind(self, name, depth=0):
    """'scalar', 'composite' (a constrained array or record), a constraint
    text for an unconstrained one-dimensional array, or None."""
    if name in SCALARS:
      return 'scalar'
    if name in UNCONSTRAINED:
      return UNCONSTRAINED[name]
    if depth > 8 or name not in self.decls:
      return None
    toks, it = self.decls[name]
    body = [t.text for t in toks[it.first:it.last]]
    if set(body) & {'access', 'file', 'protected', 'units'}:
      return None
    is_ = it.first + 2
    if it.kind == 'subtype':
      m, after = self.mark(toks, is_ + 1, it.last)
      base = self.kind(toks[m].text, depth + 1)
      if base is None:
        return None
      if after < it.last and toks[after].text in ('(', 'range'):
        return 'composite' if base not in ('scalar',) else 'scalar'
      return base
    nxt = toks[is_ + 1].text
    if nxt == '(':
      return 'scalar'  # an enumeration
    if nxt == 'range':
      if any(t.kind == 'num' and '.' in t.text for t in
             toks[is_:it.last]):
        return None  # a floating-point type
      return 'scalar'
    if nxt == 'record':
      return 'composite' if self.fields_ok(toks, is_ + 2, it.last, depth) \
          else None
    if nxt == 'array':
      close = match_paren(toks, is_ + 2)
      of = close + 1
      if toks[of].text != 'of':
        return None
      m, after = self.mark(toks, of + 1, it.last)
      elem = self.kind(toks[m].text, depth + 1)
      constrained = after < it.last and toks[after].text in ('(', 'range')
      if elem is None:
        return None
      # an unconstrained element (`array (...) of std_logic_vector`) takes
      # its constraint after the array's own (VHDL-2008)
      elem_c = '' if elem in ('scalar', 'composite') or constrained \
          else elem
      index = toks[is_ + 3:close]
      boxes = sum(t.text == '<>' for t in index)
      if boxes == 0:
        return '(open)' + elem_c if elem_c else 'composite'
      if boxes == 1 and len(index) == 3 and index[1].text == 'range':
        r = INDEX_RANGE.get(index[0].text)
        return r + elem_c if r else None
      return None
    return None

  def fields_ok(self, toks, a, b, depth):
    for s, e in split_depth0(toks, a, b):
      colon = skip_to(toks, s, (':',), stop=())
      if colon is None or colon >= e:
        continue
      if self.port_subtype(toks, colon + 1, e, depth + 1, need_text=False) \
          is None:
        return False
    return True

  def port_subtype(self, toks, a, b, depth=0, need_text=True, src=None):
    """The subtype indication toks[a:b], completed with a constraint when
    its type is unconstrained, as port text; None if a port cannot carry
    it."""
    m, after = self.mark(toks, a, b)
    if m >= b or toks[m].kind != 'id':
      return None
    k = self.kind(toks[m].text, depth)
    if k is None:
      return None
    constrained = after < b and toks[after].text in ('(', 'range')
    if after < b and not constrained:
      return None
    if k not in ('scalar', 'composite') and constrained:
      # an unconstrained array given its constraint: the constraint must
      # not name a parameter of the subprogram
      if any(t.text in ("'",) for t in toks[after:b]):
        return None
      k = 'composite'
    if not need_text:
      return k if k in ('scalar', 'composite') else None
    text = src[toks[a].start:toks[b - 1].end]
    return text if k in ('scalar', 'composite') else text + k


def port_base(designator, toks_text):
  if designator.startswith('"'):
    op = designator[1:-1]
    return OPERATORS.get(designator, op + '_op' if op.isalpha() else None)
  if designator.startswith('\\'):
    return None
  return designator


def subprogram_uses(src, toks, it, types, used):
  """The Use of a function or procedure declaration, or None."""
  k = it.first
  if toks[k].text == 'impure':
    return None
  if toks[k].text == 'pure':
    k += 1
  is_function = toks[k].text == 'function'
  desig = toks[k + 1]
  base = port_base(desig.text, None)
  if base is None:
    return None
  k += 2
  if toks[k].text in ('generic',):
    return None
  if toks[k].text == 'parameter':
    k += 1
  params = []
  if toks[k].text == '(':
    close = match_paren(toks, k)
    params = interface_list(toks, k + 1, close)
    if params is None:
      return None
    k = close + 1
  ret = None
  if is_function:
    if toks[k].text != 'return':
      return None
    stop = skip_to(toks, k + 1, ('is', ';'), stop=())
    stop = it.last if stop is None or stop > it.last else stop
    if any(t.text == 'of' for t in toks[k + 1:stop]):
      return None
    ret = types.port_subtype(toks, k + 1, stop, src=src)
    if ret is None:
      return None
  elif toks[k].text not in (';', 'is'):
    return None

  def fresh(name):
    n = name
    while n in used:
      n += '_x'
    used.add(n)
    return n

  name = src[desig.start:desig.end]
  ports, body, decls, args, sens, outs = [], [], [], [], [], []
  for cls, names, mode, (a, b), _ in params:
    if cls == 'file':
      return None
    sub = types.port_subtype(toks, a, b, src=src)
    if sub is None:
      return None
    for n in names:
      if mode == 'in':
        p = fresh(f'{base}_{n}')
        ports.append(f'{p} : in {sub}')
        args.append(p)
        sens.append(p)
      elif is_function:
        return None
      elif mode == 'out' and cls == 'signal':
        p = fresh(f'{base}_{n}')
        ports.append(f'{p} : out {sub}')
        args.append(p)
        outs.append(p)
      elif mode in ('out', 'inout') and cls in (None, 'variable'):
        p = fresh(f'{base}_{n}')
        v = f'v_{p}'
        decls.append(f'variable {v} : {sub};')
        if mode == 'inout':
          pi = fresh(f'{base}_{n}_in')
          ports.append(f'{pi} : in {sub}')
          sens.append(pi)
          body.append(f'{v} := {pi};')
        ports.append(f'{p} : out {sub}')
        args.append(v)
        outs.append((p, v))
      else:
        return None
  if is_function:
    r = fresh(f'{base}_result')
    ports.append(f'{r} : out {ret}')
    if desig.kind == 'str' and len(args) in (1, 2):
      op = desig.text[1:-1]
      call = f'{op} {args[0]}' if len(args) == 1 else \
          f'{args[0]} {op} {args[1]}'
    elif desig.kind == 'str':
      return None
    else:
      call = name + (f'({", ".join(args)})' if args else '')
    return Use(f'function {name}', ports, [f'{r} <= {call};'], [])
  if not outs or not sens:
    return None
  label = fresh(f'{base}_call')
  lines = [f'{label} : process ({", ".join(sens)})']
  lines += [f'  {d}' for d in decls]
  lines.append('begin')
  lines += [f'  {s}' for s in body]
  lines.append(f'  {name}({", ".join(args)});')
  for o in outs:
    if isinstance(o, tuple):
      lines.append(f'  {o[0]} <= {o[1]};')
  lines.append('end process;')
  return Use(f'procedure {name}', ports, lines, [])


def package_uses(src, toks, start, end, types, used):
  """The Uses of the declarations of a package declaration."""
  uses = []
  for it in decl_items(toks, start, end):
    try:
      if it.kind in ('function', 'procedure', 'pure', 'impure'):
        u = subprogram_uses(src, toks, it, types, used)
      elif it.kind == 'constant':
        u = constant_use(src, toks, it, types, used)
      elif it.kind in ('type', 'subtype'):
        u = type_use(src, toks, it, types, used)
      else:
        u = None
    except (Unsure, IndexError):
      u = None
    if u is not None:
      uses.append(u)
  return uses


def constant_use(src, toks, it, types, used):
  colon = skip_to(toks, it.first, (':',))
  if colon is None:
    return None
  init = skip_to(toks, colon, (':=',))
  stop = init if init is not None else it.last
  names = [toks[k] for k in range(it.first + 1, colon) if toks[k].kind == 'id']
  sub = types.port_subtype(toks, colon + 1, stop, src=src)
  if sub is None:
    return None
  m, after = types.mark(toks, colon + 1, stop)
  k = types.kind(toks[m].text)
  ports, body = [], []
  for n in names:
    s = sub
    if k not in ('scalar', 'composite') and after == stop:
      # an unconstrained constant takes its value's range
      s = src[toks[colon + 1].start:toks[stop - 1].end] + \
          f'({src[n.start:n.end]}\'range)'
    p = n.text + '_value'
    while p in used:
      p += '_x'
    used.add(p)
    ports.append(f'{p} : out {s}')
    body.append(f'{p} <= {src[n.start:n.end]};')
  return Use(f'constant {", ".join(n.text for n in names)}', ports, body, [])


def type_use(src, toks, it, types, used):
  name = toks[it.first + 1]
  if types.kind(name.text) is None:
    return None
  sub = types.port_subtype(toks, it.first + 1, it.first + 2, src=src)
  if sub is None:
    return None
  pi, po = name.text + '_in', name.text + '_out'
  while pi in used or po in used:
    pi += '_x'
    po += '_x'
  used.update((pi, po))
  return Use(f'{it.kind} {name.text}', [f'{pi} : in {sub}',
                                         f'{po} : out {sub}'],
             [f'{po} <= {pi};'], [])


def user_source(header, contexts, pkgs, entity, uses, prelude=()):
  """The user's source; `prelude` (the instances of generic packages,
  each with its context clause) comes first."""
  if header and prelude:
    header += ('\n-- A generic package is used through an instance of it, '
               'each generic\n-- without a default given a value of its '
               'type.')
  lines = [header] + list(prelude)
  seen = set()
  for c in contexts:
    for clause in c:
      if clause.lower() not in seen:
        seen.add(clause.lower())
        lines.append(clause)
  for p in pkgs:
    lib, name = p if isinstance(p, tuple) else ('work', p)
    if lib != 'work' and f'library {lib};' not in seen:
      seen.add(f'library {lib};')
      lines.append(f'library {lib};')
    lines.append(f'use {lib}.{name}.all;')
  lines += ['', f'entity {entity} is', '  port (']
  ports = [p for u in uses for p in u.ports]
  lines += [f'    {p}{";" if i + 1 < len(ports) else ""}'
            for i, p in enumerate(ports)]
  lines += ['  );', f'end entity {entity};', '',
            f'architecture cob of {entity} is', 'begin']
  lines += [f'  {b}' for u in uses for b in u.body]
  lines += [f'end architecture cob;', '']
  return '\n'.join(lines)


def context_clauses(src, toks, p):
  """The library / use / context clauses before toks[p], one per item."""
  start = context_start(toks, p)
  return [src[toks[a].start:toks[b].end]
          for a, b in split_depth0(toks, start, p) if b < p]


class Ghdl:
  """Analysis and synthesis of a case and a candidate user with GHDL."""

  def __init__(self, exe):
    self.exe = exe

  def run(self, workdir, std, *args):
    try:
      r = subprocess.run([self.exe] + list(args[:1]) +
                         [f'--std={std.split()[0]}', '-frelaxed'] +
                         std.split()[1:] + [
                          f'--workdir={workdir}', '-P.'] + list(args[1:]),
                         capture_output=True, cwd=workdir, timeout=300)
    except subprocess.TimeoutExpired:
      return False
    return r.returncode == 0

  def originals(self, workdir, files, extra=()):
    """The VHDL standard GHDL analyzes the case's files under, or None.
    A file is a name or (name, library); `extra` are files of the -map
    libraries, analyzed as needed (in as many passes as their order
    takes) but not required."""
    files = [f if isinstance(f, tuple) else (f, 'work') for f in files]
    # a case on the Synopsys packages (std_logic_arith, ...) needs
    # -fsynopsys, which GHDL then needs for every later step too: it travels
    # in the `std` string
    for std in ('08', '19', '93c', '08 -fsynopsys', '93c -fsynopsys'):
      for f in os.listdir(workdir):
        if f.endswith('.cf'):
          os.remove(os.path.join(workdir, f))
      if not extra:
        if all(self.run(workdir, std, '-a', f'--work={lib}', f)
               for f, lib in files):
          return std
        continue
      todo = list(extra) + files
      while todo:
        left = [(f, lib) for f, lib in todo
                if not self.run(workdir, std, '-a', f'--work={lib}', f)]
        if len(left) == len(todo):
          break
        todo = left
      if not set(todo) & set(files):
        return std
    return None

  def check_values(self, workdir, std, entity, strict=False, stop='1ns'):
    """{port: bool} of the check ports after a GHDL simulation at time 0,
    or None when it does not run -- with `strict`, also when it ends in an
    error (a bound check failure, ...): --assert-level=none silences only
    assertions, and the VCD is written up to the failure."""
    if not self.run(workdir, std, '-e', entity):
      return None
    try:
      r = subprocess.run([self.exe, '-r', f'--std={std.split()[0]}', '-frelaxed']
                     + std.split()[1:] + [
                      f'--workdir={workdir}', entity, '--vcd=checks.vcd',
                      f'--stop-time={stop}', '--assert-level=none'],
                     capture_output=True, cwd=workdir, timeout=60)
    except subprocess.TimeoutExpired:
      return None
    if strict and r.returncode != 0:
      return None
    path = os.path.join(workdir, 'checks.vcd')
    if not os.path.isfile(path):
      return None
    ids, values, depth = {}, {}, 0
    for line in open(path, errors='replace'):
      w = line.split()
      if w[:1] == ['$scope']:
        depth += 1
      elif w[:1] == ['$upscope']:
        depth -= 1
      elif w[:1] == ['$var'] and depth == 1 and w[4].startswith('check_'):
        ids[w[3]] = w[4]
      elif line[:1] in '01' and line[1:].strip() in ids:
        values[ids[line[1:].strip()]] = line[0] == '1'
    return values

  def netlist(self, workdir, std, unit):
    """GHDL's Verilog netlist of `unit` (an entity or a configuration),
    its assertions left out, or None."""
    try:
      r = subprocess.run([self.exe, '--synth', f'--std={std.split()[0]}',
                          '-frelaxed'] + std.split()[1:] + [
                          f'--workdir={workdir}', '-P.', '--no-formal',
                          '--out=verilog', unit],
                         capture_output=True, cwd=workdir, timeout=300)
    except subprocess.TimeoutExpired:
      return None
    if r.returncode != 0:
      return None
    return r.stdout.decode('latin-1')

  def synthesizes(self, workdir, std, path, entity):
    return self.run(workdir, std, '-a', path) and \
        self.run(workdir, std, '--synth', '--out=none', entity)


class Nvc:
  """Analysis, elaboration and simulation of a case with nvc: the gate of a
  self-check, result or constant variant of a case GHDL cannot take (it
  rejects the case, cannot synthesize the variant, or does not run it).
  nvc has no synthesis, so such a variant is only known to be legal VHDL
  that elaborates and runs to its end."""

  def __init__(self, exe):
    self.exe = exe

  def run(self, workdir, std, *args, timeout=300):
    try:
      r = subprocess.run([self.exe, f'--std={std}', '--work=work'] +
                         list(args), capture_output=True, cwd=workdir,
                         timeout=timeout)
    except subprocess.TimeoutExpired:
      return False
    return r.returncode == 0

  def analyze(self, workdir, std, files):
    shutil.rmtree(os.path.join(workdir, 'work'), ignore_errors=True)
    return all(self.run(workdir, std, '-a', '--relaxed', f) for f in files)

  def originals(self, workdir, files):
    """The VHDL standard nvc analyzes the case's files under, or None."""
    for std in ('2008', '2019', '1993'):
      if self.analyze(workdir, std, files):
        return std
    return None

  def check_values(self, workdir, std, entity):
    """{port: bool} of the check ports at the end of a 1 ns run, or None
    when it does not elaborate or does not run to its end (any non-zero
    exit, a failed `severity failure` assertion included)."""
    if not self.run(workdir, std, '-e', entity, '-r', '--stop-time=1ns',
                    '--exit-severity=failure', '--wave=checks.vcd',
                    '--format=vcd'):
      return None
    path = os.path.join(workdir, 'checks.vcd')
    if not os.path.isfile(path):
      return None
    ids, values, depth = {}, {}, 0
    for line in open(path, errors='replace'):
      w = line.split()
      if w[:1] == ['$scope']:
        depth += 1
      elif w[:1] == ['$upscope']:
        depth -= 1
      elif w[:1] == ['$var'] and depth == 1 and w[4].startswith('check_'):
        ids[w[3]] = w[4]
      elif line[:1] == 's' and len(w) == 2 and w[1] in ids:
        values[ids[w[1]]] = w[0][1:].lower() == 'true'
    return values


NVC_HEADER = ('-- nvc-gated: GHDL does not take this case, so nvc (not GHDL) '
              'analyzed,\n-- elaborated and ran this variant to its end; no '
              'tool synthesized it.\n')
# the GHDL refusals after which a variant is tried again with nvc
NVC_FALLBACK = ('ghdl rejects the case', 'ghdl does not synthesize it',
                'ghdl does not simulate it')
NVC = None  # the Nvc of --nvc, set by main()
# a case named as an error test (VESTs non_compliant and disputed, GHDL's
# err_* synthesis tests): GHDL refusing it is the point, and nvc taking it
# does not make it a design
NEGATIVE = re.compile(r'non_compliant|disputed|(^|/)err|error|fail|bad|crash',
                      re.I)


def nvc_marked(new):
  """The variant text with NVC_HEADER after its generated header."""
  k = new.find('Do not edit.\n')
  k = 0 if k < 0 else k + len('Do not edit.\n')
  return new[:k] + NVC_HEADER + new[k:]


def checked_variant_nvc(case_dir, files, top_file, new, top, exposed, nvc,
                        scratch, what, simulate='run'):
  """checked_variant with nvc as the gate: nvc analyzes the case and the
  variant in its place, elaborates the top and runs it to its end (any
  non-zero exit refuses it); for a self-check, its check values."""
  what = f'{what} (nvc)'
  if NEGATIVE.search(os.path.relpath(os.path.join(case_dir, top_file),
                                     ROOT)):
    return f'{what}: an error test'
  new = nvc_marked(new)
  work = tempfile.mkdtemp(dir=scratch)
  try:
    local = [os.path.basename(f) for f in files]
    if len(set(local)) != len(local):
      return f'{what}: file names clash'
    for f in files:
      if not os.path.isfile(os.path.join(case_dir, f)):
        return f'{what}: missing file'
      shutil.copy(os.path.join(case_dir, f), work)
    std = nvc.originals(work, local)
    if std is None:
      return f'{what}: nvc rejects the case'
    # the upstream case itself must run to its end without an error: an
    # error test (an assertion of severity error, a bound check, nvc's
    # `fail` regressions) is not a design
    if not nvc.run(work, std, '-e', top, '-r', timeout=60):
      return f'{what}: nvc does not run the case'
    for f, text in variant_files(top_file, new):
      with open(os.path.join(work, os.path.basename(f)), 'w',
                encoding='latin-1') as out:
        out.write(text)
    if not nvc.analyze(work, std, local):
      return f'{what}: nvc rejects the variant'
    values = nvc.check_values(work, std, top)
    if values is None:
      return f'{what}: nvc does not run it'
    if simulate == 'run':
      return ('variant', top_file, new, exposed, what, top)
    if set(values) != set(exposed):
      return f'{what}: nvc does not run it'
    false = frozenset(n for n, v in values.items() if not v)
    return ('variant', top_file, new, exposed, what, top, false)
  finally:
    shutil.rmtree(work, ignore_errors=True)


def analysis_order(case_dir, files, nvc, scratch):
  """The case's files in an order nvc analyzes them all in (each pass
  analyzes what the previous ones made possible), else `files`.  A batch
  line may name an architecture before its entity: Surelog takes the files
  in any order, a VHDL tool does not."""
  work = tempfile.mkdtemp(dir=scratch)
  try:
    for f in files:
      if not os.path.isfile(os.path.join(case_dir, f)):
        return files
      shutil.copy(os.path.join(case_dir, f), work)
    for std in ('2008', '2019', '1993'):
      shutil.rmtree(os.path.join(work, 'work'), ignore_errors=True)
      order, rest = [], list(files)
      while rest:
        left = [f for f in rest if not nvc.run(
            work, std, '-a', '--relaxed', os.path.basename(f))]
        if len(left) == len(rest):
          break
        order += [f for f in rest if f not in left]
        rest = left
      if not rest:
        return order
    return files
  finally:
    shutil.rmtree(work, ignore_errors=True)


def checker(tool):
  return checked_variant_nvc if isinstance(tool, Nvc) else checked_variant


USER_HEADER = ('-- Generated by scripts/gen_vhdl_cob.py: a user of the '
               'package(s) of this case,\n-- whose ports drive their '
               'subprograms and observe their results, constants\n-- and '
               'types, so that the package is synthesized.  Do not edit.')


def map_libraries(case_dir, args):
  """{absolute path: library} of the files the case's -map files name."""
  libs = {}
  for i, a in enumerate(args[:-1]):
    if a != '-map':
      continue
    path = os.path.normpath(os.path.join(case_dir, args[i + 1]))
    if not os.path.isfile(path):
      continue
    base = os.path.dirname(path)
    for m in re.finditer(r'library\s+(\w+)\s+([^;]*);', open(path).read()):
      for f in m.group(2).split(','):
        for hit in sorted(glob.glob(os.path.join(base, f.strip()))):
          libs[os.path.normpath(hit)] = m.group(1).lower()
  return libs


# a value for a generic constant without a default, by its type mark
GENERIC_VALUES = {'integer': '4', 'natural': '4', 'positive': '4',
                  'boolean': 'false', 'bit': "'0'", 'std_logic': "'0'",
                  'std_ulogic': "'0'"}


def generic_instance(src, toks, i, lib, inst):
  """(start of the package's declarations, `package inst is new
  lib.name ...;`) of the generic package at toks[i], or None when a
  generic is not a constant, or has no default and no GENERIC_VALUES
  type."""
  k = i + 3
  close = match_paren(toks, k + 1)
  assoc = []
  for a, b in split_depth0(toks, k + 2, close):
    if toks[a].text in ('type', 'package', 'function', 'procedure', 'pure',
                        'impure'):
      return None
    if toks[a].text == 'constant':
      a += 1
    colon = skip_to(toks, a, (':',), stop=())
    if colon is None or colon >= b:
      return None
    names = [t.text for t in toks[a:colon] if t.kind == 'id']
    if any(t.kind != 'id' and t.text != ',' for t in toks[a:colon]):
      return None
    m = colon + 1 + (toks[colon + 1].text == 'in')
    if skip_to(toks, m, (':=',), stop=()) is not None and \
        skip_to(toks, m, (':=',), stop=()) < b:
      continue
    value = GENERIC_VALUES.get(toks[m].text) if m + 1 == b else None
    if value is None:
      return None
    assoc += [f'{n} => {value}' for n in names]
  if toks[close + 1].text != ';':
    return None
  gmap = f' generic map ({", ".join(assoc)})' if assoc else ''
  return close + 2, (f'package {inst} is new {lib}.{toks[i + 1].text}'
                     f'{gmap};')


def package_user(case_dir, files, ghdl, scratch, libs=None):
  """(source, [Use]) of a user of the case's packages, or a reason."""
  try:
    return package_user_(case_dir, files, ghdl, scratch, libs or {})
  except (Unsure, IndexError, ValueError) as e:
    return f'unsure: {e}'


def package_user_(case_dir, files, ghdl, scratch, libs):
  per_file = []
  lib_of = {}
  pkgs, contexts, all_uses = [], [], []
  used = set()
  names = set()
  for f in files:
    p = os.path.join(case_dir, f)
    if not os.path.isfile(p):
      return 'missing file'
    src = open(p, encoding='latin-1').read()
    toks = tokenize(src)
    found = packages(toks)
    per_file.append((src, toks, found))
    lib_of[id(toks)] = libs.get(os.path.normpath(p), 'work')
    for name, _, _, _ in found:
      names.add(name)
  # a generic package is used through an instance of it (generic_instance)
  starts, instances = {}, []
  for src, toks, found in per_file:
    for name, i, e, generic in found:
      if not generic:
        starts[(id(toks), i)] = i + 3
        continue
      inst = f'{name}_cob_inst'
      while inst in names:
        inst += '_x'
      got = generic_instance(src, toks, i, lib_of[id(toks)], inst)
      if got is not None:
        starts[(id(toks), i)] = got[0]
        instances.append(((id(toks), i), inst, got[1]))
  types = Types([(toks, decl_items(toks, starts[(id(toks), i)], e))
                 for _, toks, found in per_file for _, i, e, g in found
                 if (id(toks), i) in starts])
  used |= names
  prelude = []
  # the case's subject is its last file (its log is named after it); the
  # others are dependencies, each the subject of a case of its own
  for src, toks, found in per_file[-1:]:
    for name, i, e, generic in found:
      if (id(toks), i) not in starts:
        continue
      uses = package_uses(src, toks, starts[(id(toks), i)], e, types, used)
      if uses:
        ctx = context_clauses(src, toks, i)
        if generic:
          inst = next((n, t) for key, n, t in instances
                      if key == (id(toks), i))
          lib = lib_of[id(toks)]
          prelude += ctx + ([f'library {lib};'] if lib != 'work' else []) \
              + [inst[1], '']
          pkgs.append(('work', inst[0]))
        else:
          pkgs.append((lib_of[id(toks)], name))
        contexts.append(ctx)
        all_uses += uses
  if not all_uses:
    return 'no usable declaration'
  entity = f'{pkgs[0][1]}_use'
  while entity in names:
    entity += '_x'
  if ghdl is None:
    return 'no ghdl'
  work = tempfile.mkdtemp(dir=scratch)
  try:
    mine = [os.path.normpath(os.path.join(case_dir, f)) for f in files]
    local, extra = [], []
    for k, path in enumerate(list(dict.fromkeys(mine + list(libs)))):
      name = f'f{k}_{os.path.basename(path)}'
      shutil.copy(path, os.path.join(work, name))
      (local if path in mine else extra).append(
          (name, libs.get(path, 'work')))
    std = ghdl.originals(work, local, extra)
    if std is None:
      return 'ghdl rejects the case'
    path = os.path.join(work, 'user.vhd')
    keep = []
    for u in all_uses:
      with open(path, 'w', encoding='latin-1') as out:
        out.write(user_source('', contexts, pkgs, entity, [u], prelude))
      if ghdl.synthesizes(work, std, path, entity):
        keep.append(u)
    if not keep:
      return 'nothing ghdl synthesizes'
    text = user_source(USER_HEADER, contexts, pkgs, entity, keep, prelude)
    with open(path, 'w', encoding='latin-1') as out:
      out.write(text)
    if not ghdl.synthesizes(work, std, path, entity):
      return 'ghdl rejects the combined user'
    return text, keep
  finally:
    shutil.rmtree(work, ignore_errors=True)


# ---------------------------------------------------------------- the cases

def parse_line(line):
  args = shlex.split(line)
  cwd = args[args.index('-cd') + 1] if '-cd' in args else '.'
  return args, cwd


def is_vhdl(arg):
  return re.search(r'\.vhdl?$', arg, re.I) is not None


def top_of(case_dir, args, allow_configured=False):
  """(file, entity) of the case's top: the entity no unit of the case
  instantiates, the last one when several are."""
  files = [a for i, a in enumerate(args) if is_vhdl(a) and
           (i == 0 or args[i - 1] != '-l')]
  found = []
  instantiated = set()
  for f in files:
    p = os.path.join(case_dir, f)
    if not os.path.isfile(p):
      continue
    src = open(p, encoding='latin-1').read()
    toks = tokenize(src)
    for name in entities(toks):
      found.append((f, name))
    for i in range(len(toks) - 3):
      if toks[i].text == 'entity' and toks[i - 1].text == ':':
        k = i + 1
        while toks[k + 1].text == '.':
          k += 2
        instantiated.add(toks[k].text)
      if toks[i].text == ':' and toks[i + 2].text in ('port', 'generic') and \
          toks[i + 3].text == 'map':
        instantiated.add(toks[i + 1].text)
      if toks[i].text == 'component' and toks[i - 1].text == ':':
        instantiated.add(toks[i + 1].text)
  if not allow_configured and \
      top_configured(case_dir, files, instantiated, found):
    return None, None
  if '-top' in args:
    t = args[args.index('-top') + 1].lower()
    for f, n in found:
      if n == t:
        return f, n
  cands = [x for x in found if x[1] not in instantiated] or found
  return cands[-1] if cands else (None, None)


def top_configured(case_dir, files, instantiated, found):
  """Does a configuration declaration of the case bind the would-be top?
  Its block configuration names the architecture's components, which the
  variant must not disturb: such a case is left alone."""
  tops = {n for _, n in found if n not in instantiated}
  for f in files:
    p = os.path.join(case_dir, f)
    if not os.path.isfile(p):
      continue
    toks = tokenize(open(p, encoding='latin-1').read())
    for i in range(len(toks) - 3):
      if toks[i].text == 'configuration' and toks[i + 2].text == 'of' and \
          toks[i + 3].text in tops:
        return True
  return False


def rewrite_args(args, src_dir, dst_dir, top_file, new_top):
  """The case's command line, run from dst_dir, on the originals in src_dir
  except the top file (or the files new_top, a dict, maps)."""
  if not isinstance(new_top, dict):
    new_top = {top_file: new_top}
  out = []

  def rel(path):
    p = os.path.normpath(os.path.join(src_dir, path))
    return os.path.relpath(p, dst_dir) if os.path.exists(p) else path

  i = 0
  while i < len(args):
    a = args[i]
    if a in ('-l', '-cd', '-top', '-o', '-d'):
      out += [a, args[i + 1]]
      i += 2
      continue
    if a in new_top:
      out.append(new_top[a])
    elif a.startswith('+incdir+'):
      out.append('+incdir+' + '+'.join(rel(x) for x in a[8:].split('+')))
    elif a.startswith('-I') and len(a) > 2:
      out.append('-I' + rel(a[2:]) + ('/' if a.endswith('/') else ''))
    elif not a.startswith(('-', '+')):
      out.append(rel(a))
    else:
      out.append(a)
    i += 1
  return out


def case_units(case_dir, files, top_file):
  """{unit: {port: mode}} of the entities and components of the case's files
  other than top_file.  A unit declared twice with different ports is left
  out: which one an instance binds is not known here."""
  units, clash = {}, set()
  for f in files:
    p = os.path.join(case_dir, f)
    if f == top_file or not os.path.isfile(p):
      continue
    try:
      found = unit_port_modes(tokenize(open(p, encoding='latin-1').read()))
    except (Unsure, IndexError, ValueError):
      continue
    for name, modes in found.items():
      if name in units and units[name] != modes:
        clash.add(name)
      units[name] = modes
  for name in clash:
    del units[name]
  return units


def case_procs(case_dir, files, top_file):
  """{procedure: formals} of the case's files other than top_file."""
  maps = []
  for f in files:
    p = os.path.join(case_dir, f)
    if f == top_file or not os.path.isfile(p):
      continue
    try:
      maps.append(procedure_formals(
          tokenize(open(p, encoding='latin-1').read())))
    except (Unsure, IndexError, ValueError):
      continue
  return merge_formals(*maps)


# An architecture in another file than its entity (`reg4` in one file, its
# `struct` architecture in the next) is rewritten as one source: the two
# files are joined around a marker naming the second, the variant is made
# from the joined text, and it is split back into one variant per file.
# Every edit stays on its own side: the port clause and the package go with
# the entity, the signal declarations and processes with the architecture.
SPLIT = '\n-- gen_vhdl_cob: the next file is {}\n'
SPLIT_RE = re.compile(r'\n-- gen_vhdl_cob: the next file is (\S+)\n')
SPLIT_HEADER = ('-- Generated by scripts/gen_vhdl_cob.py from the upstream '
                'file of the same name:\n-- the signals of the top '
                'architecture are ports of its entity, written\n-- in {}.  '
                'Do not edit.\n')


def arch_file_of(case_dir, files, top_file, top):
  """(file, joined source, foreign ids) when the architecture the top binds
  is in another file of the case, else None.  With several architectures of
  the top in the case's files, the top binds the one analyzed last (GHDL
  and Surelog alike), which must then be alone in its file; `foreign ids`
  are the identifiers of the others, which stay as they are and must not
  name a signal that becomes a port."""
  found = []
  for f in files:
    p = os.path.join(case_dir, f)
    if not os.path.isfile(p):
      continue
    try:
      toks = tokenize(open(p, encoding='latin-1').read())
      archs = architectures(toks, top)
    except (Unsure, IndexError, ValueError):
      return None
    found += [(f, toks, a) for a in archs]
  if not found:
    return None
  chosen = found[-1][0]
  if (len(found) > 1 and found[-2][0] == chosen) or chosen == top_file or \
      any(f == top_file for f, _, _ in found) or \
      files.count(chosen) != 1 or files.count(top_file) != 1:
    return None
  foreign = set()
  for f, toks, a in found[:-1]:
    if files.count(f) != 1:
      return None
    try:
      foreign |= {t.text for t in toks[a:find_end(toks, a + 1)]
                  if t.kind == 'id'}
    except (Unsure, IndexError, ValueError):
      return None
  a = open(os.path.join(case_dir, top_file), encoding='latin-1').read()
  b = open(os.path.join(case_dir, chosen), encoding='latin-1').read()
  if SPLIT_RE.search(a) or SPLIT_RE.search(b):
    return None
  return chosen, a + SPLIT.format(chosen) + b, frozenset(foreign)


def arch_elsewhere(case_dir, files, top_file, top):
  """Does a file of the case other than top_file (or top_file twice) hold
  an architecture of the top?"""
  if files.count(top_file) != 1:
    return True
  for f in files:
    p = os.path.join(case_dir, f)
    if f == top_file or not os.path.isfile(p):
      continue
    try:
      if architectures(tokenize(open(p, encoding='latin-1').read()), top):
        return True
    except (Unsure, IndexError, ValueError):
      return True
  return False


def variant_files(top_file, new):
  """[(case file, its variant)]: a joined variant is split back."""
  m = SPLIT_RE.search(new)
  if m is None:
    return [(top_file, new)]
  name = os.path.basename(top_file)
  stem, ext = os.path.splitext(name)
  return [(top_file, new[:m.start()] + '\n'),
          (m.group(1), SPLIT_HEADER.format(f'{stem}.cob{ext}') +
           new[m.end():])]


def top_has_ports(src, top):
  """Does the top entity already have ports (the case is synthesizable as it
  is)?"""
  try:
    toks = tokenize(src)
    return entity_parts(toks, entities(toks)[top])[1] is not None
  except (Unsure, IndexError, ValueError, KeyError):
    return False


def case_files(args):
  return [a for i, a in enumerate(args) if is_vhdl(a) and
          (i == 0 or args[i - 1] != '-l')]


def has_entity(case_dir, files):
  for f in files:
    p = os.path.join(case_dir, f)
    if os.path.isfile(p) and entities(
        tokenize(open(p, encoding='latin-1').read())):
      return True
  return False


def user_line(args, case_dir, dst_dir, new_name):
  """The case's command line with the package user after its files."""
  new_args = rewrite_args(args, case_dir, dst_dir, None, None)
  last = max(i for i, a in enumerate(new_args) if is_vhdl(a) and
             (i == 0 or new_args[i - 1] != '-l'))
  new_args.insert(last + 1, new_name)
  li = new_args.index('-l')
  new_args[li + 1] = new_name + '.log'
  return ' '.join(shlex.quote(a) for a in new_args)


def variant_line(args, case_dir, dst_root, cwd, top_file, new, write,
                 top=None):
  """The command line of a variant, written next to its case's copy.  A
  variant whose top needs simulation time runs under -synth."""
  dst_dir = os.path.join(dst_root, cwd)
  names = {}
  for f, text in variant_files(top_file, new):
    stem, ext = os.path.splitext(os.path.basename(f))
    names[f] = os.path.join(os.path.dirname(f), f'{stem}.cob{ext}')
    if write:
      os.makedirs(os.path.join(dst_dir, os.path.dirname(f)), exist_ok=True)
      with open(os.path.join(dst_dir, names[f]), 'w',
                encoding='latin-1') as out:
        out.write(text)
  new_args = rewrite_args(args, case_dir, dst_dir, top_file, names)
  # the log is named after the variant
  li = new_args.index('-l')
  new_args[li + 1] = os.path.basename(names[top_file]) + '.log'
  if top is not None and '-synth' not in new_args and needs_synth(new, top):
    new_args.insert(new_args.index('-parse') + 1
                    if '-parse' in new_args else 0, '-synth')
  return ' '.join(shlex.quote(a) for a in new_args)


def variant_names(cwd, top_file, new):
  """{suite path of each file of the variant: its text}; the first is the
  top file's, which names the case's log."""
  files = {}
  for f, text in variant_files(top_file, new):
    stem, ext = os.path.splitext(os.path.basename(f))
    files[os.path.normpath(os.path.join(cwd, os.path.dirname(f),
                                        f'{stem}.cob{ext}'))] = text
  return files


def checked_variant(case_dir, files, top_file, new, top, exposed, ghdl,
                    scratch, what='configured top', simulate=False,
                    analyze_only=False):
  """('variant', ...) if GHDL analyzes the case with the variant in place of
  its top file and synthesizes the top, else a reason.  With
  `analyze_only`, only a variant GHDL rejects where it accepts the case is
  refused."""
  kept = ('variant', top_file, new, exposed, what, top)
  work = tempfile.mkdtemp(dir=scratch)
  try:
    local = [os.path.basename(f) for f in files]
    if len(set(local)) != len(local):
      return kept if analyze_only else f'{what}: file names clash'
    for f in files:
      if not os.path.isfile(os.path.join(case_dir, f)):
        return kept if analyze_only else f'{what}: missing file'
      shutil.copy(os.path.join(case_dir, f), work)
    std = ghdl.originals(work, local)
    if std is None:
      return kept if analyze_only else f'{what}: ghdl rejects the case'
    for f, text in variant_files(top_file, new):
      with open(os.path.join(work, os.path.basename(f)), 'w',
                encoding='latin-1') as out:
        out.write(text)
    for f in os.listdir(work):
      if f.endswith('.cf'):
        os.remove(os.path.join(work, f))
    if not all(ghdl.run(work, std, '-a', f) for f in local):
      return f'{what}: ghdl rejects the variant'
    if analyze_only:
      return kept
    if not ghdl.run(work, std, '--synth', '--out=none', top):
      return f'{what}: ghdl does not synthesize it'
    if not simulate:
      return ('variant', top_file, new, exposed, what, top)
    values = ghdl.check_values(work, std, top, strict=simulate == 'run')
    if simulate == 'run':  # it must run to its end; its values are not checks
      if values is None:
        return f'{what}: ghdl does not simulate it'
      return ('variant', top_file, new, exposed, what, top)
    if values is None or set(values) != set(exposed):
      return f'{what}: ghdl does not simulate it'
    false = frozenset(n for n, v in values.items() if not v)
    return ('variant', top_file, new, exposed, what, top, false)
  finally:
    shutil.rmtree(work, ignore_errors=True)


# ------------------------------------------- configured self-checking cases
#
# A configured top -- a configuration declaration (or a configuration
# specification in its architecture) binds its component instances to
# entities -- is usually a VESTs or nvc test OF the configuration: the
# generic values, the architecture or the entity it binds decide whether
# the checks hold, and those checks are often in the BOUND entity, not in
# the top.  Its configured self-check variant makes every such check an
# output of the top: each bound entity's check processes drive out ports
# check_<n> as in a self-check variant, its component declarations (and the
# port map of a binding that has one) gain the same ports, and each
# instance connects them to an out port check_<n> of the top.  The design
# is then elaborated THROUGH the configuration: GHDL synthesizes and runs
# the configuration, not the entity, and a check that holds is the
# configuration's own doing -- under the default binding most of these
# designs do not even elaborate.

CONFIGURED_HEADER = (
    '-- Generated by scripts/gen_vhdl_cob.py from the upstream file of the '
    'same name:\n'
    '-- each self-check of the top architecture, and of each entity a '
    'configuration\n'
    '-- binds to one of its component instances, drives an out port '
    'check_<n> of\n'
    '-- the top, TRUE when the check passes, so that the netlist of the\n'
    '-- configuration keeps them.  A check process\'s leading `wait for` is '
    'removed:\n'
    '-- the port holds the value of the check once the design has settled, '
    'as does a\n'
    '-- signal assignment whose `after` delay is removed (a netlist has no '
    'time).  Do\n-- not edit.\n')

INSTANCE_HEADER = (
    '-- Generated by scripts/gen_vhdl_cob.py from the upstream file of the '
    'same name:\n'
    '-- each self-check of the top architecture, and of each entity bound to '
    'one of\n'
    '-- its instances (by its own name or by `entity`), drives an out port '
    'check_<n>\n'
    '-- of the top, TRUE when the check passes, so that a netlist keeps '
    'them.  A\n'
    '-- check process\'s leading `wait for` is removed: the port holds the '
    'value of the\n'
    '-- check once the design has settled, as does a signal assignment whose '
    '`after`\n'
    '-- delay is removed (a netlist has no time).  Do not edit.\n')


def configurations_of(toks):
  """{configuration: entity} of the configuration declarations."""
  out = {}
  for i in range(len(toks) - 4):
    if toks[i].text == 'configuration' and toks[i + 2].text == 'of' and \
        toks[i + 3].kind == 'id' and toks[i + 4].text == 'is':
      out[toks[i + 1].text] = toks[i + 3].text
  return out


def config_bindings(toks, top):
  """[(component, entity, port map close)] of the component configurations
  of the configuration declarations of `top` and of the configuration
  specifications of its architecture: `entity` is the entity bound
  (through a configuration declaration too), None when the binding is
  `open`; `port map close` is the index of the `)` that closes the
  binding's port map, or None.  Raises Unsure on one it cannot read."""
  cfg_of = configurations_of(toks)
  regions = []
  for i in range(len(toks) - 4):
    if toks[i].text == 'configuration' and toks[i + 2].text == 'of' and \
        toks[i + 3].text == top and toks[i + 4].text == 'is':
      j = i + 5
      while not (toks[j].text == 'end' and toks[j + 1].text != 'for'):
        j += 1
      regions.append((i + 5, j))
  for a in architectures(toks, top):
    regions.append((a + 5, arch_parts(toks, a)[2]))
  out = []
  for lo, hi in regions:
    for i in range(lo, hi):
      if toks[i].text != 'for':
        continue
      k = i + 1
      while toks[k].kind == 'id' and toks[k + 1].text == ',':
        k += 2
      if toks[k].kind != 'id' or toks[k + 1].text != ':':
        continue
      comp = toks[k + 2].text
      m = k + 3
      if toks[m].text == 'end':
        continue
      if toks[m].text != 'use':
        raise Unsure('incremental binding')
      m += 1
      if toks[m].text in ('entity', 'configuration'):
        kind = toks[m].text
        name = toks[m + 1].text
        m += 2
        while toks[m].text == '.':
          name = toks[m + 1].text
          m += 2
        if kind == 'entity' and toks[m].text == '(':
          m = match_paren(toks, m) + 1
        ent = name if kind == 'entity' else cfg_of.get(name)
        if ent is None:
          raise Unsure('configuration of another file')
      elif toks[m].text == 'open':
        ent = None
        m += 1
      else:
        raise Unsure('binding')
      close = None
      if toks[m].text == 'generic' and toks[m + 1].text == 'map':
        m = match_paren(toks, m + 2) + 1
      if toks[m].text == 'port' and toks[m + 1].text == 'map':
        close = match_paren(toks, m + 2)
        m = close + 1
      if toks[m].text != ';':
        raise Unsure('binding')
      out.append((comp, ent, close))
  return out


def component_decls(toks):
  """{component: [(index of `component`, index of its `end`)]}."""
  out = collections.defaultdict(list)
  for i in range(len(toks) - 1):
    if toks[i].text == 'component' and opener(toks, i):
      out[toks[i + 1].text].append((i, find_end(toks, i + 2)))
  return out


def component_instances(toks, begin, aend):
  """[(label, unit, port map close or None, `;`, generates)] of the
  component (unit: the component name) and entity (unit: ('entity', name))
  instances of an architecture's statement part, blocks and generate
  statements included; `generates` lists the index of the `generate` of
  each generate statement around the instance, outermost first."""
  gens = [(j, find_end(toks, j + 1)) for j in range(begin, aend)
          if toks[j].text == 'generate' and opener(toks, j)]
  out = []
  for j in range(begin + 1, aend):
    if toks[j].text != ':' or toks[j - 1].kind != 'id' or \
        toks[j - 2].text not in (';', 'begin', 'generate'):
      continue
    m = j + 1
    if toks[m].text == 'component':
      m += 1
    if toks[m].text == 'entity':
      name = toks[m + 1].text
      m += 2
      while toks[m].text == '.':
        name = toks[m + 1].text
        m += 2
      if toks[m].text == '(':
        m = match_paren(toks, m) + 1
      unit = ('entity', name)
    elif toks[m].kind == 'id' and toks[m + 1].text in ('generic', 'port',
                                                         ';'):
      unit = toks[m].text
      m += 1
    else:
      continue
    if toks[m].text == 'generic' and toks[m + 1].text == 'map':
      m = match_paren(toks, m + 2) + 1
    close = None
    if toks[m].text == 'port' and toks[m + 1].text == 'map':
      close = match_paren(toks, m + 2)
      m = close + 1
    if toks[m].text != ';':
      continue
    out.append((toks[j - 1].text, unit, close, m,
                [a for a, b in gens if a < j < b]))
  return out


def configured_check_variant(src, top, drop=frozenset(), once=False,
                             unconfigured=False):
  """(new source, {port: 'out'}) of the configured self-check variant, or
  None when no check reaches the top.  The top ports named in `drop` are
  not made (their checks stay in the bound entity, `open`).  With
  `unconfigured` (the instance self-check of a case no configuration
  declaration binds), None also when no check of a bound entity reaches
  the top: the top's own checks are the self-check variant's."""
  # the bound entities first: their check processes drive ports of their own
  toks = tokenize(src)
  ents = entities(toks)
  bound = {}
  for comp, ent, _ in config_bindings(toks, top):
    if bound.setdefault(comp, ent) != ent:
      raise Unsure('component bound to two entities')
  for comp in component_decls(toks):
    if comp not in bound and comp in ents:
      bound[comp] = comp  # the default binding
  arch = architectures(toks, top)
  if len(arch) != 1:
    return None
  _, begin, aend = arch_parts(toks, arch[0])
  used = set()
  for _, unit, _, _, _ in component_instances(toks, begin, aend):
    ent = unit[1] if isinstance(unit, tuple) else bound.get(unit)
    if ent in ents and ent != top:
      used.add(ent)
  checks = {}
  new = src
  for ent in sorted(used, key=lambda e: ents[e]):
    toks = tokenize(new)
    res = check_variant(new, toks, ent, frozenset(), True, once, True, True)
    if res is not None:
      new, ports = res
      checks[ent] = sorted(ports, key=lambda n: int(n.split('_')[1]))
  # then their component declarations, bindings and instances
  edits = []
  toks = tokenize(new)
  ids = {t.text for t in toks if t.kind == 'id'}
  ports = {}  # top port: (instance, check)
  counter = [0]

  def fresh():
    while True:
      counter[0] += 1
      n = f'check_{counter[0]}'
      if n not in ids:
        return n

  wanted = {comp: checks[e] for comp, e in bound.items() if e in checks}
  vectors = []  # (signal, range, port) of the generated instances' checks
  decls = component_decls(toks)
  for comp, chk in wanted.items():
    for c, end in decls.get(comp, []):
      port = skip_to(toks, c + 2, ('port',), stop=('end',))
      text = ';\n      '.join(f'{n} : out boolean' for n in chk)
      if port is not None:
        edits.append((toks[match_paren(toks, port + 1) - 1].end,
                      ';\n      ' + text))
      else:
        edits.append((toks[end].start, f'port (\n      {text});\n  '))
  for comp, ent, close in config_bindings(toks, top):
    if close is not None and comp in wanted:
      edits.append((toks[close - 1].end, ', ' + ', '.join(
          f'{n} => {n}' for n in wanted[comp])))
  _, begin, aend = arch_parts(toks, architectures(toks, top)[0])
  for label, unit, close, semi, gen in component_instances(toks, begin,
                                                           aend):
    chk = checks.get(unit[1]) if isinstance(unit, tuple) else \
        wanted.get(unit)
    if not chk:
      continue
    # an instance of a for-generate drives one element of a boolean_vector
    # over the generate's range per check, the port being its AND
    index = None
    if gen:
      if len(gen) != 1:
        raise Unsure('checked instance in nested generate statements')
      g = gen[0]
      k = g - 1
      while k > begin and toks[k].text not in ('for', ';', 'begin',
                                                'generate', 'if', 'case'):
        k -= 1
      if toks[k].text != 'for' or toks[k + 2].text != 'in' or \
          toks[k - 1].text != ':':
        raise Unsure('checked instance in a generate statement')
      index = (toks[k + 1].text,
               new[toks[k + 3].start:toks[g - 1].end])
    assoc = []
    for n in chk:
      p = fresh()
      if p in drop:
        assoc.append(f'{n} => open')
      elif index is None:
        ports[p] = (label, n)
        assoc.append(f'{n} => {p}')
      else:
        ports[p] = (label, n)
        vec = f'cob_{p}'
        while vec in ids:
          vec += '_x'
        vectors.append((vec, index[1], p))
        assoc.append(f'{n} => {vec}({index[0]})')
    if close is not None:
      edits.append((toks[close - 1].end, ', ' + ', '.join(assoc)))
    else:
      edits.append((toks[semi].start, ' port map (' + ', '.join(assoc) +
                    ')'))
  if vectors:
    edits.append((toks[begin].start, ''.join(
        f'signal {v} : boolean_vector({r});\n' for v, r, _ in vectors)))
    edits.append((toks[begin].end, ''.join(
        f'\n  {p} <= and {v};' for v, _, p in vectors)))
  if ports:
    e = entities(toks)[top]
    generic, port, _, _ = entity_parts(toks, e)
    decl = ';\n    '.join(f'{p} : out boolean' for p in ports)
    if port is not None:
      edits.append((toks[port[1] - 1].end, ';\n    ' + decl))
    else:
      at = toks[generic[1] + 1].end if generic is not None else \
          toks[e + 2].end
      edits.append((at, '\n  port (\n    ' + decl + ');'))
  for a, text in sorted(edits, key=lambda x: x[0], reverse=True):
    new = new[:a] + text + new[a:]
  # last, the checks of the top itself
  toks = tokenize(new)
  res = check_variant(new, toks, top, drop, True, once, True, True)
  own = {}
  if res is not None:
    new, own = res
  if not ports and (unconfigured or not own):
    return None
  header = INSTANCE_HEADER if unconfigured else CONFIGURED_HEADER
  if vectors:
    header += ('-- The instances of a for-generate drive one element of a '
               'boolean_vector cob_<port>\n-- per check, over the generate\'s '
               'range: the port is its AND.\n')
  return header + untimed(new), dict({p: 'out' for p in ports}, **own)


# what makes a netlist depend on simulation time.  A value of type TIME
# (`time`, `delay_length`, a `3 ns` literal) is data like any other
# physical value: GHDL synthesizes it, and the gate judges the variant.
TIMED_WORDS = {'wait', 'now', 'after', 'file', 'textio'}


def untimed(src):
  """`src` with the `after` delay of each signal assignment of a single
  waveform element removed (`p2 <= p1 after 10 ns;` is `p2 <= p1;`): a
  netlist has no time, and with constant drivers the value the signal
  settles to is the same.  Raises Unsure when a wait, `now`, an `after` or
  a file is left anywhere."""
  toks = tokenize(src)
  cuts = []
  for i, t in enumerate(toks):
    if t.text != 'after' or t.kind != 'id':
      continue
    semi = skip_to(toks, i, (';',), stop=())
    k = i - 1
    while k > 0 and toks[k].text not in (';', 'begin', '<=', 'generate',
                                         'then', 'else', 'is'):
      k -= 1
    if semi is None or toks[k].text != '<=' or any(
        toks[x].text in (',', 'when', 'else', 'after', 'reject',
                         'inertial', 'transport')
        for x in range(k + 1, semi) if x != i):
      raise Unsure('timed waveform')
    cuts.append((toks[i - 1].end, toks[semi].start))
  for a, b in reversed(cuts):
    src = src[:a] + src[b:]
  if any(t.kind == 'id' and t.text in TIMED_WORDS for t in tokenize(src)):
    raise Unsure('time')
  return src


YOSYS = None  # the yosys of --yosys, set by main()


def proves_true(netlist, ports, scratch):
  """Does yosys prove each of `ports` constant TRUE in GHDL's Verilog
  netlist, which must have no state (whatever the top's inputs are)?"""
  work = tempfile.mkdtemp(dir=scratch)
  try:
    with open(os.path.join(work, 'netlist.v'), 'w') as f:
      f.write(netlist)
    script = ('read_verilog netlist.v; hierarchy -auto-top; proc; flatten; '
              'opt; select -assert-none t:*dff* t:*dlatch* t:*mem*; '
              'sat -verify ' + ' '.join(f'-prove {p} 1' for p in ports))
    r = subprocess.run([YOSYS, '-q', '-p', script], capture_output=True,
                       cwd=work, timeout=300)
    return r.returncode == 0
  except subprocess.TimeoutExpired:
    return False
  finally:
    shutil.rmtree(work, ignore_errors=True)


def configured_gate(case_dir, files, top_file, new, top, exposed, units,
                    ghdl, scratch, what='configured self-check'):
  """('variant', ..., honoured) if GHDL analyzes the case with the
  configured self-check variant in place of its top file, synthesizes and
  runs each of `units` (its configurations) with every check TRUE, and
  yosys proves each check port constant TRUE in GHDL's netlist; the
  frozenset of the check ports FALSE in GHDL's simulation; or a reason.
  `honoured` says what the DEFAULT binding of the top makes of the same
  checks."""
  work = tempfile.mkdtemp(dir=scratch)
  try:
    local = [os.path.basename(f) for f in files]
    if len(set(local)) != len(local):
      return f'{what}: file names clash'
    for f in files:
      if not os.path.isfile(os.path.join(case_dir, f)):
        return f'{what}: missing file'
      shutil.copy(os.path.join(case_dir, f), work)
    std = ghdl.originals(work, local)
    if std is None:
      return f'{what}: ghdl rejects the case'
    for f, text in variant_files(top_file, new):
      with open(os.path.join(work, os.path.basename(f)), 'w',
                encoding='latin-1') as out:
        out.write(text)
    for f in os.listdir(work):
      if f.endswith('.cf'):
        os.remove(os.path.join(work, f))
    if not all(ghdl.run(work, std, '-a', f) for f in local):
      return f'{what}: ghdl rejects the variant'
    nets, false = [], set()
    for unit in units:
      net = ghdl.netlist(work, std, unit)
      if net is None:
        return f'{what}: ghdl does not synthesize it'
      nets.append(net)
      # it runs to its end (or 1 ms): the checks hold once it has settled
      values = ghdl.check_values(work, std, unit, strict=True, stop='1ms')
      if values is None or set(values) != set(exposed):
        return f'{what}: ghdl does not simulate it'
      false |= {n for n, v in values.items() if not v}
    if false:
      return frozenset(false)
    if not all(proves_true(net, sorted(exposed), scratch) for net in nets):
      return f'{what}: yosys does not prove the checks'
    if units == [top]:
      honoured = f'{what}: no configuration declaration'
    else:
      net = ghdl.netlist(work, std, top)
      if net is None:
        honoured = 'configured self-check: default binding not synthesizable'
      elif not proves_true(net, sorted(exposed), scratch):
        honoured = 'configured self-check: default binding fails a check'
      else:
        honoured = 'configured self-check: default binding passes too'
    return ('variant', top_file, new, exposed, what, top, honoured)
  finally:
    shutil.rmtree(work, ignore_errors=True)


def configured_job(case_dir, files, top_file, src, top, ghdl, scratch,
                   classic=None, unconfigured=False):
  """The configured self-check variant of a configured case, keeping only
  the checks that hold in GHDL's simulation; else, with `classic` (the
  classic variant and its ports), that one if GHDL synthesizes it; else a
  reason.  With `unconfigured`, the instance self-check of a case with no
  configuration declaration (configured_check_variant)."""
  what = 'instance self-check' if unconfigured else 'configured self-check'
  res = f'{what}: no yosys'
  units = []
  for f in files:
    p = os.path.join(case_dir, f)
    if os.path.isfile(p) and not unconfigured:
      units += [c for c, e in configurations_of(tokenize(
          open(p, encoding='latin-1').read())).items() if e == top]
  units = units or [top]
  for once in ((False, True) if YOSYS is not None else ()):
    drop = frozenset()
    for _ in range(3):
      try:
        new = configured_check_variant(src, top, drop, once, unconfigured)
      except (Unsure, IndexError, ValueError, KeyError):
        new = f'{what}: parse'
      if not isinstance(new, tuple):
        res = new or f'{what}: none'
        break
      res = configured_gate(case_dir, files, top_file, new[0], top, new[1],
                            units, ghdl, scratch, what)
      if not isinstance(res, frozenset):
        break
      if res == set(new[1]):
        res = f'{what}: every check fails in ghdl'
        break
      drop = drop | res
    else:
      res = f'{what}: ghdl results unstable'
    if not isinstance(res, str) or res != f'{what}: ghdl rejects the variant':
      break
  if not isinstance(res, str) or classic is None:
    return res
  again = checked_variant(case_dir, files, top_file, classic[0], top,
                          classic[1], ghdl, scratch)
  if isinstance(again, str):
    return res
  return again + (res,)


def instance_check_job(case_dir, files, top_file, src, top, ghdl, scratch):
  """The instance self-check variant of a case no configuration declaration
  binds: the checks of the entities bound to the top's instances become
  ports of the top, gated as a configured self-check is."""
  if not isinstance(ghdl, Ghdl):  # the proof needs GHDL's netlist
    return 'instance self-check: nvc cannot synthesize it'
  return configured_job(case_dir, files, top_file, src, top, ghdl, scratch,
                        unconfigured=True)


def self_check_job(case_dir, files, top_file, src, top, ghdl, scratch):
  """The self-check variant of a case, keeping only the checks that hold
  in GHDL's simulation (a check that fails there is one the upstream test
  expects to fail), or a reason.  One GHDL does not synthesize is tried
  again with its variables reinitialized (check_variant)."""
  first = None
  # a variant GHDL rejects is tried again in the VHDL-93 form (once)
  for once in (False, True):
    res = self_check_job_(case_dir, files, top_file, src, top, ghdl,
                          scratch, False, once)
    if res == 'self-check: ghdl does not synthesize it':
      again = self_check_job_(case_dir, files, top_file, src, top, ghdl,
                              scratch, True, once)
      res = again if not isinstance(again, str) else res
    first = first or res
    if not isinstance(res, str):
      return res
    if res != 'self-check: ghdl rejects the variant':
      break
  return first


def result_job(case_dir, files, top_file, src, top, ghdl, scratch):
  """The result variant of a case, checked as a self-check is (GHDL
  analyzes, synthesizes and runs it), or a reason; one GHDL does not
  synthesize is tried again with its variables reinitialized."""
  first = None
  # a variant GHDL rejects is tried again in the VHDL-93 form (once)
  for once in (False, True):
    res = None
    for reinit in (False, True):
      new = result_variant(src, tokenize(src), top, reinit, once)
      if new is None:
        res = res or 'result: none'
        break
      again = checker(ghdl)(case_dir, files, top_file, new[0], top, new[1],
                            ghdl, scratch, 'result', simulate='run')
      if not isinstance(again, str) or \
          again != 'result: ghdl does not synthesize it':
        res = again
        break
      res = res or again
    if not isinstance(res, str):
      return res
    first = first or res
    if res != 'result: ghdl rejects the variant':
      break
  return first


def constant_job(case_dir, files, top_file, src, top, ghdl, scratch):
  """The constant variant of a case, checked as a result variant is (GHDL
  analyzes, synthesizes and runs it), or a reason."""
  new = constant_variant(src, tokenize(src), top)
  if new is None:
    return 'constant: none'
  return checker(ghdl)(case_dir, files, top_file, new[0], top, new[1],
                       ghdl, scratch, 'constant', simulate='run')


def chained_job(jobs, *args):
  """The variant of the first of `jobs` GHDL accepts, or the reason the
  first one was refused.  When GHDL accepts none, the kinds it refused for
  a reason of NVC_FALLBACK are tried again, in the same order, with nvc
  (NVC) as the gate."""
  first = None
  again = []
  for job in jobs:
    res = job(*args)
    if not isinstance(res, str):
      return res
    first = first or res
    if res.endswith(NVC_FALLBACK):
      again.append(job)
  if NVC is not None:
    case_dir, files, top_file, src, top, _, scratch = args
    for job in again:
      res = job(case_dir, files, top_file, src, top, NVC, scratch)
      if not isinstance(res, str):
        return res
  return first


def self_check_job_(case_dir, files, top_file, src, top, ghdl, scratch,
                    reinit, once=False):
  drop = frozenset()
  for _ in range(2):
    try:
      chk = check_variant(src, tokenize(src), top, drop, reinit, once)
    except (Unsure, IndexError, ValueError, KeyError):
      return 'self-check: parse'
    if chk is None:
      return 'self-check: every check fails in ghdl'
    res = checker(ghdl)(case_dir, files, top_file, chk[0], top, chk[1],
                        ghdl, scratch, 'self-check', simulate=True)
    if isinstance(res, str):
      return res
    if not res[6]:
      return res[:6]
    drop = drop | res[6]
  return 'self-check: ghdl results unstable'


def generate(suite, write, verbose, ghdl=None, pool=None, scratch=None):
  src_root = os.path.join(ROOT, suite)
  dst_root = os.path.join(ROOT, suite + SUFFIX)
  stats = collections.Counter()
  lines = []
  # The cases that bind one of several architectures of their top
  # (arch_file_of) come last: one is kept only if no other case writes one
  # of its files with other contents -- the cases binding the other
  # architectures of the top would overwrite its variant of the top's file
  # -- and no other case has its log (another order of the same files)
  written = {}
  logs = set()
  several = set()  # their positions in `lines`
  deferred = []
  users = []  # (position in lines, args, cwd, future)
  for line in open(os.path.join(src_root, 'batch.txt')):
    if not line.strip():
      continue
    args, cwd = parse_line(line)
    several.discard(len(lines))  # the previous case wrote no line
    case_dir = os.path.join(src_root, cwd)
    top_file, top = top_of(case_dir, args)
    if top_file is None:
      files = case_files(args)
      if has_entity(case_dir, files):
        # a configuration binds the top: its configured self-check variant
        # (configured_job), else its classic variant, kept only if GHDL
        # still analyzes the case with it and synthesizes the top
        top_file, top = top_of(case_dir, args, allow_configured=True)
        if top_file is None or ghdl is None or any(
            a in ('-map', '-L') or a.startswith('-work') for a in args):
          stats['configured top'] += 1
          continue
        src = open(os.path.join(case_dir, top_file),
                   encoding='latin-1').read()
        try:
          classic = variant(src, top, None,
                            case_units(case_dir, files, top_file),
                            case_procs(case_dir, files, top_file))
        except (Unsure, IndexError, ValueError):
          classic = (None, None)
        users.append((len(lines), args, cwd, pool.submit(
            configured_job, case_dir, files, top_file, src, top, ghdl,
            scratch, classic if classic[0] is not None else None)))
        lines.append(None)
        continue
      elif ghdl is None or any(a == '-L' or a.startswith('-work')
                               for a in args):
        stats['package user: not tried'] += 1
      else:
        users.append((len(lines), args, cwd, pool.submit(
            package_user, case_dir, files, ghdl, scratch,
            map_libraries(case_dir, args))))
        lines.append(None)
      continue
    src = open(os.path.join(case_dir, top_file), encoding='latin-1').read()
    why = collections.Counter()
    others = case_files(args)
    joined = arch_file_of(case_dir, others, top_file, top)
    if joined is not None:
      others = [f for f in others if f != joined[0]]
      src = joined[1]
      if joined[2]:
        several.add(len(lines))
    try:
      new, exposed = variant(src, top, why,
                             case_units(case_dir, others, top_file),
                             case_procs(case_dir, others, top_file),
                             joined is None and not arch_elsewhere(
                                 case_dir, others, top_file, top),
                             joined[2] if joined is not None else
                             frozenset())
    except Unsure as e:
      new, exposed = None, 'unsure: ' + str(e)
      if verbose:
        print(f'{suite}/{cwd}/{top_file}: unsure: {e}')
    except (IndexError, ValueError) as e:
      new, exposed = None, 'unsure: parse'
      if verbose:
        print(f'{suite}/{cwd}/{top_file}: parse: {e!r}')
    for r, c in why.items():
      stats['internal: ' + r] += c
    if new is None and exposed == 'nothing':
      reasons = sorted(set(why) - {'unused'})
      stats['nothing because: ' + (' + '.join(reasons) or 'unused')] += 1
      if verbose:
        print(f'{suite}/{cwd}/{top_file}: nothing: {dict(why)}')
    # what cannot have its signals exposed may still be a self-check (the
    # check variant only adds ports and rewrites the check processes; GHDL
    # judges it)
    if new is None and (exposed in ('nosignal', 'nothing') or
                        exposed.startswith('unsure')) and \
        ghdl is not None:
      try:
        chk = check_variant(src, tokenize(src), top)
      except (Unsure, IndexError, ValueError, KeyError):
        chk = None
      try:
        res = result_variant(src, tokenize(src), top)
      except (Unsure, IndexError, ValueError, KeyError):
        res = None
      try:
        cst = constant_variant(src, tokenize(src), top)
      except (Unsure, IndexError, ValueError, KeyError):
        cst = None
      try:
        ins = YOSYS is not None and configured_check_variant(
            src, top, unconfigured=True)
      except (Unsure, IndexError, ValueError, KeyError):
        ins = None
      # the kinds are tried in this order, the next one only when GHDL
      # refuses the previous: the checks of the bound entities first, which
      # take the top's own with them
      jobs = [j for j, v in ((instance_check_job, ins or None),
                             (self_check_job, chk), (result_job, res),
                             (constant_job, cst)) if v is not None]
      if jobs:
        users.append((len(lines), args, cwd, pool.submit(
            chained_job, jobs, case_dir, case_files(args), top_file, src,
            top, ghdl, scratch)))
        lines.append(None)
        continue
    if new is None:
      stats[exposed] += 1
      if exposed in ('nosignal', 'nothing') and top_has_ports(src, top):
        stats[exposed + ' (top has ports)'] += 1
      continue
    if ghdl is not None and not any(a in ('-map', '-L') for a in args):
      # GHDL judges the rewrite: a variant it rejects where it accepts the
      # original is dropped.  One it cannot synthesize is kept -- most are
      # GHDL limitations, or upstream cases written to fail.
      users.append((len(lines), args, cwd, pool.submit(
          checked_variant, case_dir, case_files(args), top_file, new, top,
          exposed, ghdl, scratch, 'classic', analyze_only=True)))
      lines.append(None)
      continue
    if len(lines) in several:
      deferred.append((len(lines), args, cwd,
                       ('variant', top_file, new, exposed, None, top)))
      lines.append(None)
      continue
    files = variant_names(cwd, top_file, new)
    written.update(files)
    logs.add(next(iter(files)))
    stats['variant'] += 1
    stats['in ports'] += sum(m == 'in' for m in exposed.values())
    stats['out ports'] += sum(m == 'out' for m in exposed.values())
    lines.append(variant_line(args, case_dir, dst_root, cwd, top_file, new,
                              write, top))
  results = []
  for pos, args, cwd, fut in users:
    res = fut.result()
    if isinstance(res, tuple) and res[0] == 'variant':
      if pos in several:
        deferred.append((pos, args, cwd, res))
        continue
      files = variant_names(cwd, res[1], res[2])
      written.update(files)
      logs.add(next(iter(files)))
    results.append((pos, args, cwd, res))
  for pos, args, cwd, res in deferred:
    if res[4] in (None, 'classic') and ghdl is not None:
      # a classic variant is gated as a self-check is: GHDL synthesizes the
      # top, or else nvc elaborates and runs it
      case_dir = os.path.join(src_root, cwd)
      _, top_file, new, exposed, _, vtop = res[:6]
      gated = checked_variant(case_dir, case_files(args), top_file, new,
                              vtop, exposed, ghdl, scratch, 'classic')
      if isinstance(gated, str) and NVC is not None:
        gated = checked_variant_nvc(
            case_dir, analysis_order(case_dir, case_files(args), NVC,
                                     scratch),
            top_file, new, vtop, exposed, NVC, scratch, 'classic')
      if isinstance(gated, str):
        stats[gated] += 1
        if verbose:
          print(f'{suite}/{cwd}/{args[args.index("-l") + 1]}: {gated}')
        continue
      res = gated
    files = variant_names(cwd, res[1], res[2])
    if any(written.get(f, t) != t for f, t in files.items()) or \
        next(iter(files)) in logs:
      stats['variant: another case writes its files'] += 1
      if verbose:
        print(f'{suite}/{cwd}/{args[args.index("-l") + 1]}: variant: '
              'another case writes its files')
      continue
    written.update(files)
    logs.add(next(iter(files)))
    results.append((pos, args, cwd, res))
  for pos, args, cwd, res in results:
    case_dir = os.path.join(src_root, cwd)
    if isinstance(res, tuple) and res[0] == 'variant' and res[4] is None:
      _, top_file, new, exposed, _, vtop = res  # no GHDL
      stats['variant'] += 1
      stats['in ports'] += sum(m == 'in' for m in exposed.values())
      stats['out ports'] += sum(m == 'out' for m in exposed.values())
      lines[pos] = variant_line(args, case_dir, dst_root, cwd, top_file, new,
                                write, vtop)
      continue
    if isinstance(res, tuple) and res[0] == 'variant':
      _, top_file, new, exposed, what, vtop = res[:6]
      if len(res) > 6 and isinstance(res[6], str):
        stats[res[6]] += 1  # configured: what the default binding does
        if verbose:
          print(f'{suite}/{cwd}/{args[args.index("-l") + 1]}: {res[6]}')
      if verbose and what.endswith('(nvc)'):
        print(f'{suite}/{cwd}/{args[args.index("-l") + 1]}: variant ({what})')
      stats['variant'] += 1
      stats[f'variant ({what})'] += 1
      stats['in ports'] += sum(m == 'in' for m in exposed.values())
      stats['out ports'] += sum(m == 'out' for m in exposed.values())
      lines[pos] = variant_line(args, case_dir, dst_root, cwd, top_file, new,
                                write, vtop)
      continue
    if isinstance(res, str) and res.startswith(('configured', 'instance',
                                                'self-check',
                                                'classic', 'result',
                                                'constant')):
      stats[res] += 1
      if verbose:
        print(f'{suite}/{cwd}/{args[args.index("-l") + 1]}: {res}')
      continue
    if isinstance(res, str):
      stats['package user: ' + res] += 1
      if verbose:
        print(f'{suite}/{cwd}/{args[args.index("-l") + 1]}: package user: {res}')
      continue
    text, uses = res
    stats['package user'] += 1
    stats['package uses'] += len(uses)
    files = case_files(args)
    stem, ext = os.path.splitext(os.path.basename(files[-1]))
    new_name = f'{stem}.use{ext}'
    dst_dir = os.path.join(dst_root, cwd)
    lines[pos] = user_line(args, case_dir, dst_dir, new_name)
    if write:
      os.makedirs(dst_dir, exist_ok=True)
      with open(os.path.join(dst_dir, new_name), 'w',
                encoding='latin-1') as f:
        f.write(text)
  lines = [x for x in lines if x is not None]
  if write and lines:
    with open(os.path.join(dst_root, 'batch.txt'), 'w') as f:
      f.write('\n'.join(lines) + '\n')
    with open(os.path.join(dst_root, suite + SUFFIX + '.sl'), 'w') as f:
      f.write('-batch batch.txt\n')
    for lic in LICENSE_FILES:
      if os.path.isfile(os.path.join(src_root, lic)):
        shutil.copy(os.path.join(src_root, lic), dst_root)
    with open(os.path.join(dst_root, 'README.md'), 'w') as f:
      f.write(f'# {suite}{SUFFIX}\n\n'
              f'Controllable / observable variants of the cases of '
              f'[{suite}](../{suite}), generated by\n'
              f'`scripts/gen_vhdl_cob.py {suite}`; do not edit by hand.\n\n'
              f'In each generated `*.cob.vhd[l]` file the signals of the top '
              f'architecture are\nports of the entity: a signal nothing '
              f'drives is an `in` port, a driven one an\n`out` port.  The '
              f'case\'s other files are used where they are, in ../{suite}.\n'
              f'The upstream license of {suite} applies to the generated '
              f'files.\n\n'
              f'A case that is nothing but packages gets a generated '
              f'`*.use.vhd[l]` instead:\nan entity whose ports drive the '
              f'packages\' functions and procedures and\nobserve their '
              f'results, constants and types, run after the case\'s own '
              f'files.\nEach use in it is one GHDL synthesizes.\n')
      if any('(nvc)' in k for k in stats):
        f.write('\nA variant whose header says `nvc-gated` is of a case GHDL '
                'does not take\n(it rejects the case, cannot synthesize the '
                'variant or does not run it):\nnvc analyzed, elaborated and '
                'ran it to its end instead, and no tool\nsynthesized it.\n')
  return stats


def main():
  ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
  ap.add_argument('suites', nargs='*', default=SUITES)
  ap.add_argument('--stats', action='store_true', help='write nothing')
  ap.add_argument('-v', '--verbose', action='store_true')
  ap.add_argument('--ghdl', default=shutil.which('ghdl'),
                  help='GHDL, which checks the users of package-only cases '
                  '(default: from PATH; without it they are not written)')
  ap.add_argument('--nvc', default=shutil.which('nvc'),
                  help='nvc, the gate of a self-check, result or constant '
                  'variant GHDL cannot take (default: from PATH; without it '
                  'there is no such variant)')
  ap.add_argument('--yosys', default=shutil.which('yosys'),
                  help='yosys, which proves the check ports of a configured '
                  'self-check variant constant TRUE in GHDL\'s netlist '
                  '(default: from PATH; without it there is no such '
                  'variant)')
  ap.add_argument('-j', '--jobs', type=int, default=os.cpu_count())
  opt = ap.parse_args()
  global NVC, YOSYS
  NVC = Nvc(opt.nvc) if opt.nvc and opt.ghdl else None
  YOSYS = opt.yosys
  if opt.ghdl is None:
    print('warning: no ghdl: package-only cases get no user')
  ghdl = Ghdl(opt.ghdl) if opt.ghdl else None
  scratch = tempfile.mkdtemp(prefix='gen_vhdl_cob.')
  pool = concurrent.futures.ThreadPoolExecutor(opt.jobs)
  total = collections.Counter()
  for suite in opt.suites:
    if not opt.stats:
      shutil.rmtree(os.path.join(ROOT, suite + SUFFIX), ignore_errors=True)
    s = generate(suite, not opt.stats, opt.verbose, ghdl, pool, scratch)
    total += s
    print(f'{suite}:\n  ' + '\n  '.join(f'{k}: {v}'
                                          for k, v in sorted(s.items())))
  print('total: ' + ', '.join(f'{k} {v}' for k, v in sorted(total.items())))
  pool.shutdown()
  shutil.rmtree(scratch, ignore_errors=True)
  return 0


if __name__ == '__main__':
  sys.exit(main())
