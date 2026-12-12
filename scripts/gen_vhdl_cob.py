#!/usr/bin/env python3
"""Generate controllable / observable variants of the third-party VHDL tests.

Most cases of the upstream VHDL suites (GHDL, nvc, VESTs, ...) have a top
entity WITHOUT PORTS: everything is internal signals.  A synthesis flow
reading such a case keeps nothing (no output depends on anything), and one
that drives the case from a testbench cannot reach it.  For each case whose
top architecture is synthesizable (no `wait for`, `after`, `now`, files),
this script writes a variant of the file holding the top entity in which the
architecture's signals become ports of the entity:

  * a signal nothing in the architecture drives becomes an `in` port --
    CONTROLLABLE (its initial value is kept as the port default);
  * a signal the architecture drives becomes an `out` port -- OBSERVABLE
    (VHDL-2008 lets the architecture read it back).

Everything else in the file is copied verbatim.  A signal is left internal
whenever the script cannot be sure: its type uses a name declared in the
architecture or the entity (not visible from the port clause), it is passed
to a procedure, aliased, or connected to an instance whose port modes are
not in the case's own files.

The upstream suites are never modified.  The variants form sibling suites,
third_party/tests/<Suite>Cob/, with a batch.txt that names the generated file
in place of the original one and reaches the case's other files where they
are, so the same Surelog command line runs on them.

  scripts/gen_vhdl_cob.py              # regenerate every <Suite>Cob
  scripts/gen_vhdl_cob.py GhdlSynth    # one suite
  scripts/gen_vhdl_cob.py --stats      # report only, write nothing
"""

import argparse
import collections
import os
import re
import shlex
import shutil
import sys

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


def tokenize(src):
  toks = []
  i, n = 0, len(src)
  while i < n:
    c = src[i]
    if c.isspace():
      i += 1
    elif src.startswith('--', i):
      j = src.find('\n', i)
      i = n if j < 0 else j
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
      if j < n and src[j] == '"':  # bit string literal: x"0F", 8ux"F"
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
  if toks[i].kind != 'id' or prev == 'end':
    return False
  nxt = toks[i + 1].text if i + 1 < len(toks) else ''
  if t in ('process', 'block', 'generate', 'record', 'units', 'loop'):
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
      if mode not in ('in', 'out', 'inout', 'buffer', 'linkage'):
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
    if t == 'use':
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


Signal = collections.namedtuple('Signal', 'names first semi colon init')


def signal_decls(toks, start, end):
  out = []
  j = start
  while j < end:
    if toks[j].text == '(':  # a subprogram's parameter list
      j = match_paren(toks, j) + 1
      continue
    if toks[j].text == 'signal' and toks[j - 1].text != '<<':  # not <<signal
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


def classify(toks, begin, end, sigs, units):
  """{signal: 'out' | 'in' | None (leave internal)}."""
  names = set(sigs)
  driven, read, unsure = set(), set(), set()
  targets = set()  # token indices that are assignment targets
  for s in statement_starts(toks, begin, end):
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
    pm = skip_to(toks, s, ('port',))
    if pm is not None and toks[pm + 1].text == 'map':
      unit = None
      for k2 in range(s, pm):
        if toks[k2].kind == 'id' and toks[k2].text not in (
            'entity', 'component', 'configuration', 'generic', 'map', 'work'):
          unit = toks[k2].text
          if toks[k2 + 1].text != '.':
            break
      modes = units.get(unit)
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
        j = k3 + 1
      continue
    # a procedure call: anything passed may be driven
    if toks[k].text in ('(', ';') and t.text not in (
        'if', 'case', 'for', 'while', 'loop', 'with', 'assert', 'report',
        'return', 'null', 'exit', 'next', 'wait', 'process', 'block',
        'end', 'elsif', 'else', 'when', 'begin'):
      semi = skip_to(toks, s, (';',), stop=())
      for k5 in range(s, semi or end):
        if toks[k5].text in names:
          unsure.add(toks[k5].text)
  for j in range(begin + 1, end):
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
    movable = kind in MOVABLE and not body & {'access', 'file', 'protected'}
    if kind == 'use':
      names = set()
    items.append(Item(kind, names, first, last, movable))
    j = head
  return items


def refs(toks, a, b):
  """Identifiers referenced in toks[a:b] (not selected or attribute names)."""
  return {toks[k].text for k in range(a, b) if toks[k].kind == 'id' and
          toks[k - 1].text not in ('.', "'")}


def hoist(toks, sig, items, generics, arch_uses):
  """The declarations to move into a package so that the signal's subtype and
  initial value can be written in the port clause, or None when they cannot
  all move."""
  by_name = {}
  for it in items:
    for n in it.names:
      by_name.setdefault(n, it)
  # (name, referenced from a declaration that moves): the port clause sees
  # the generics, a package does not
  need = [(n, False) for n in refs(toks, sig.colon + 1, sig.semi)]
  moved = []
  seen = set()
  while need:
    n, in_pkg = need.pop()
    if (n, in_pkg) in seen:
      continue
    seen.add((n, in_pkg))
    if n in generics:
      if in_pkg:
        return None
      continue
    it = by_name.get(n)
    if it is None:
      if arch_uses and n not in STD_NAMES:
        return None
      continue
    if not it.movable:
      return None
    if it not in moved:
      moved.append(it)
      need.extend((r, True)
                  for r in refs(toks, it.first + 1, it.last) - it.names)
  return moved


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


def variant(src, top):
  """(new source, {signal: mode}) or raise Unsure / return None when the
  case has nothing to expose."""
  toks = tokenize(src)
  ents = entities(toks)
  if top not in ents:
    raise Unsure('top entity not found')
  e = ents[top]
  generic, port, edecl, eend = entity_parts(toks, e)
  if any(opener(toks, j) for j in range(edecl, eend)):
    raise Unsure('entity has a nested construct')
  archs = architectures(toks, top)
  if not archs:
    raise Unsure('no architecture in the same file')
  if len(archs) > 1:
    raise Unsure('several architectures')
  dstart, begin, aend = arch_parts(toks, archs[-1])
  if is_timed(toks, begin, aend, dstart):
    return None, 'timed'
  sigs = signal_decls(toks, dstart, begin)
  if not sigs:
    return None, 'nosignal'
  _, arch_uses = declared_names(toks, dstart, begin)
  ebegin = skip_to(toks, edecl, ('begin',), stop=())
  ebegin = eend if ebegin is None or ebegin > eend else ebegin
  items = decl_items(toks, edecl, ebegin) + decl_items(toks, dstart, begin)
  generics = set(port_modes(toks, generic)) if generic is not None else set()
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
  # every type of the file, packages included (`local_pkg.memory`)
  file_types = list(items)
  for j in range(len(toks) - 2):
    if toks[j].text in ('type', 'subtype') and toks[j + 2].text == 'is':
      file_types += decl_items(toks, j, len(toks), limit=1)
  units = unit_port_modes(toks)
  all_names = [n for s in sigs for n in s.names]
  modes = classify(toks, begin, aend, all_names, units)
  exposed = {}
  moved = []
  for s in sigs:
    if not any(modes.get(n) for n in s.names):
      continue
    if refs(toks, s.colon + 1, s.semi) & blocked:
      continue
    if is_memory(toks, s, file_types):
      continue
    need = hoist(toks, s, items, generics | blocked, arch_uses)
    if need is None or any(it.names & attributed for it in need):
      continue
    for it in need:
      if it not in moved:
        moved.append(it)
    for n in s.names:
      if modes.get(n):
        exposed[n] = modes[n]
  if not exposed:
    return None, 'nothing'

  edits = []  # (start, end, text) on the source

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
  if moved:
    pkg = f'{top}_cob_pkg'
    moved.sort(key=lambda it: it.first)
    for it in moved:
      edits.append((toks[it.first].start, toks[it.last].end,
                     f'-- moved to package {pkg}'))
    ctx = context_start(toks, e)
    context = src[toks[ctx].start:toks[e].start] if ctx < e else ''
    body = '\n'.join('  ' + text(it.first, it.last) for it in moved)
    package = f'{context}package {pkg} is\n{body}\nend package {pkg};\n\n'
    use = f'use work.{pkg}.all;\n'
    if ctx == e:  # one insertion, in this order
      edits.append((toks[e].start, toks[e].start, package + use))
    else:
      edits.append((toks[ctx].start, toks[ctx].start, package))
      edits.append((toks[e].start, toks[e].start, use))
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


# ---------------------------------------------------------------- the cases

def parse_line(line):
  args = shlex.split(line)
  cwd = args[args.index('-cd') + 1] if '-cd' in args else '.'
  return args, cwd


def is_vhdl(arg):
  return re.search(r'\.vhdl?$', arg, re.I) is not None


def top_of(case_dir, args):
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
  if top_configured(case_dir, files, instantiated, found):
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
  except the top file."""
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
    if a == top_file:
      out.append(new_top)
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


def generate(suite, write, verbose):
  src_root = os.path.join(ROOT, suite)
  dst_root = os.path.join(ROOT, suite + SUFFIX)
  stats = collections.Counter()
  lines = []
  for line in open(os.path.join(src_root, 'batch.txt')):
    if not line.strip():
      continue
    args, cwd = parse_line(line)
    case_dir = os.path.join(src_root, cwd)
    top_file, top = top_of(case_dir, args)
    if top_file is None:
      stats['no entity'] += 1
      continue
    src = open(os.path.join(case_dir, top_file), encoding='latin-1').read()
    try:
      new, exposed = variant(src, top)
    except Unsure as e:
      stats['unsure: ' + str(e)] += 1
      if verbose:
        print(f'{suite}/{cwd}/{top_file}: unsure: {e}')
      continue
    except (IndexError, ValueError) as e:
      stats['unsure: parse'] += 1
      if verbose:
        print(f'{suite}/{cwd}/{top_file}: parse: {e!r}')
      continue
    if new is None:
      stats[exposed] += 1
      continue
    stats['variant'] += 1
    stats['in ports'] += sum(m == 'in' for m in exposed.values())
    stats['out ports'] += sum(m == 'out' for m in exposed.values())
    stem, ext = os.path.splitext(os.path.basename(top_file))
    new_name = f'{stem}.cob{ext}'
    dst_dir = os.path.join(dst_root, cwd)
    rel_top_dir = os.path.dirname(top_file)
    new_args = rewrite_args(args, case_dir, dst_dir, top_file,
                            os.path.join(rel_top_dir, new_name)
                            if rel_top_dir else new_name)
    # the log is named after the variant
    li = new_args.index('-l')
    new_args[li + 1] = new_name + '.log'
    lines.append(' '.join(shlex.quote(a) for a in new_args))
    if write:
      os.makedirs(os.path.join(dst_dir, rel_top_dir), exist_ok=True)
      with open(os.path.join(dst_dir, rel_top_dir, new_name), 'w',
                encoding='latin-1') as f:
        f.write(new)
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
              f'files.\n')
  return stats


def main():
  ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
  ap.add_argument('suites', nargs='*', default=SUITES)
  ap.add_argument('--stats', action='store_true', help='write nothing')
  ap.add_argument('-v', '--verbose', action='store_true')
  opt = ap.parse_args()
  total = collections.Counter()
  for suite in opt.suites:
    if not opt.stats:
      shutil.rmtree(os.path.join(ROOT, suite + SUFFIX), ignore_errors=True)
    s = generate(suite, not opt.stats, opt.verbose)
    total += s
    print(f'{suite}: ' + ', '.join(f'{k} {v}' for k, v in sorted(s.items())))
  print('total: ' + ', '.join(f'{k} {v}' for k, v in sorted(total.items())))
  return 0


if __name__ == '__main__':
  sys.exit(main())
