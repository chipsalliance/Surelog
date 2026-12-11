#!/usr/bin/env python3

# Copyright 2026 Alain Dargelas
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#    http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Writes the batch.txt of an imported VHDL test suite.

Run it in the test directory (third_party/tests/<Suite>):

    python3 ../../../tests/create_vhdl_batch.py <dir> [<dir> ...]

Every .vhd / .vhdl file under the given directories becomes one batch entry,
compiled through the VHDL -> UHDM builder together with the files of its
directory that declare the design units it names: the package of a use
clause, the entity of an instance (cpu : entity work.server, or by its
bare name, entity server), a component, an architecture or a PSL
verification unit, the generic package of an instantiation, and with them
their package bodies and architectures, transitively.  When several files of the directory declare
the unit, the one the test's own script analyzes last before the file is
taken, as the library GHDL builds would hold it; order.txt records that
order, one line per directory, `|` where the script cleans the library.
It is written from the upstream test scripts, which the import does not
keep:

    python3 ../../../tests/create_vhdl_batch.py --testsuite <ghdl>/testsuite <dir> ...

Without an order for the directory, the file whose name is closest is taken
(repro2.vhdl uses pkg2.vhdl, not pkg1.vhdl), and a body or an architecture
goes with the declaration whose file name is closest to its own
(ch_15_alu-b.vhd completes ch_15_alu.vhd, not ch_10_alu.vhd).  An entity
named with its architecture (entity work.reg4(behav)) is taken from a file
that has that architecture, and among equally close files of a numbered
series the latest one before the file is taken.  A unit is
also named through a library the file declares (qsim.qsim_types.token_type),
by every name of a use clause, and, under `use work.all`, by its bare name
(util.integer_list_t).  A Verilog file with the same stem next to
it (nvc's mixed-language tests: mixed1.vhd + mixed1.v) is compiled in the
same entry, and its modules are not looked for in VHDL files.  Directories
and files are sorted, so the batch, and therefore the golden log, does not
depend on the file system's order.

A file whose test is about PSL is not an entry: PSL is not a target of the
VHDL -> UHDM flow.  It is recognised by its path (psl in the name of the
file or of one of its directories: synth/psl02/assert2.vhdl is the
design the PSL units of its directory bind to), by
comment-embedded PSL (-- psl ...), or by PSL in its code: a verification
unit, a default clock, a sequence or property declaration, an
`assert always` / `cover {...}` directive, the -> / |-> / |=> operators,
the PSL built-ins next_e, until!, ..., or rose / fell / prev / stable
called in an assertion.  An ordinary `assert ... report ... severity` is
not PSL.  Such a file is still taken as a companion when another, non-PSL
entry needs a unit it declares.
"""

import argparse
import os
import re

OPTIONS = '-parse -nocache -nobuiltin -nonote -noinfo -elabuhdm'
VHDL = ('.vhd', '.vhdl')
VERILOG = ('.v', '.sv')
# The most files one entry compiles: a directory of unrelated tests that
# share unit names would otherwise pull each other in.  A whole design in
# one directory needs them all: gna/issue50/idct.d's testbench, 222 files
# (48 truncated it, and its top lost 170 of its components).
MAX_FILES = 256

ID = r'(\\[^\\]+\\|[a-z][a-z0-9_]*)'
DECLARES = [
    re.compile(r'\bentity\s+' + ID + r'\s+is\b'),
    re.compile(r'\bpackage\s+(?!body\b)' + ID + r'\s+is\b'),
    re.compile(r'\bconfiguration\s+' + ID + r'\s+of\b'),
    re.compile(r'\bcontext\s+' + ID + r'\s+is\b'),
]
# Secondary units: compiled with the primary unit they complete.
COMPLETES = [
    re.compile(r'\barchitecture\s+' + ID + r'\s+of\s+' + ID),
    re.compile(r'\bpackage\s+body\s+()' + ID),
]
NEEDS = [
    re.compile(r'\b(?:use|entity|configuration|context|new)\s+' + ID +
               r'\s*\.\s*' + ID),
    re.compile(r'\bwork\s*\.\s*()' + ID),
    re.compile(r'\b(?:architecture\s+' + ID + r'|configuration\s+' + ID +
               r')\s+of\s+' + ID),
    re.compile(r'\bpackage\s+body\s+()' + ID),
    re.compile(r'\bcomponent\s+()' + ID),
    re.compile(r':\s*(?:component\s+)?()' + ID +
               r'\s+(?:generic|port)\s+map\b'),
    # An entity instantiated by its bare name, which a use clause made
    # visible: cpu_join : entity join generic map (...); not the entity
    # class of an attribute specification (attribute a of e : entity is 1).
    re.compile(r':\s*entity\s+()(?!is\b)' + ID + r'(?![\w$])(?!\s*\.)'),
    re.compile(r'\bis\s+new\s+()' + ID),
    # A PSL verification unit names the entity it binds to:
    # vunit v (ent(arch)) { ... }
    re.compile(r'\bvunit\s+(?:\\[^\\]+\\|[a-z][a-z0-9_]*)\s*\(\s*()' + ID),
]
LIBRARIES = ('ieee', 'std')
# PSL, which the VHDL -> UHDM flow does not target (see the docstring).
# Matched in the lowercased source, comments and strings removed.
PSL = [
    re.compile(r'\b(?:vunit|vmode|vprop)\s+' + ID + r'\s*[({]'),
    re.compile(r'\bdefault\s+clock\b'),
    re.compile(r'\b(?:sequence|property)\s+' + ID + r'\s*(?:\([^;]*\))?\s*is\b'),
    re.compile(r'\b(?:assert|assume|restrict|cover)\s+'
               r'(?:always|never|eventually!)'),
    re.compile(r'\b(?:assert|assume|restrict|cover)\s*\{'),
    re.compile(r'->|\|=>'),
    re.compile(r'\b(?:next_[ae]|next_event(?:_[ae])?|eventually!|until!|'
               r'until_!?|before!|before_!?)(?!\w)'),
    re.compile(r"\bassert\b[^;]*(?<![\w'])(?:rose|fell|prev|stable)\s*\("),
]
# PSL in a comment, a statement (-- psl assert always (a -> b);) or one
# that goes on (-- psl sequence s is {...): not std.env's `-- PSL Assert
# Failed`, the title of a declaration.
PSL_COMMENT = re.compile(r'--\s*psl\b[^\n]*(?:[;({]|\bis\s*$)', re.M)


class Source:
  """The design units a VHDL file declares, completes and names."""

  def __init__(self, path):
    with open(path, errors='replace') as f:
      text = f.read().lower()
    self.psl = (bool(PSL_COMMENT.search(text)) or
                'psl' in path.lower())
    text = re.sub(r'--[^\n]*', ' ', text)
    text = re.sub(r'"[^"\n]*"', '""', text)
    self.psl = self.psl or any(rx.search(text) for rx in PSL)
    self.declares = set()
    for rx in DECLARES:
      self.declares.update(m.group(1) for m in rx.finditer(text))
    self.completes = set()
    for rx in COMPLETES:
      self.completes.update(m.group(2) for m in rx.finditer(text))
    # The architectures the file declares, and the ones it names with
    # their entity: entity work.reg4(behav), entity crashexample(behavioral).
    self.archs = {(m.group(2), m.group(1))
                  for m in COMPLETES[0].finditer(text)}
    self.named_archs = {(m.group(2), m.group(3)) for m in re.finditer(
        r'\bentity\s+(?:' + ID + r'\s*\.\s*)?' + ID + r'\s*\(\s*' + ID +
        r'\s*\)', text)}
    libraries = set(re.findall(r'\blibrary\s+' + ID, text))
    self.needs = set()
    # The units named through a library other than work: the library is
    # built from other directories of the test (use poc.vectors.all).
    self.far_needs = set()
    for rx in NEEDS:
      for m in rx.finditer(text):
        groups = [g for g in m.groups() if g is not None]
        if len(groups) == 2 and groups[0] in LIBRARIES:
          continue
        if rx is NEEDS[0] and groups[-1] == 'all':
          # use pkg.all: a package made visible by `use work.all`; not
          # use lib.all.
          if groups[0] not in libraries:
            self.needs.add(groups[0])
          continue
        self.needs.add(groups[-1])
        if rx is NEEDS[0] and groups[0] != 'work':
          self.far_needs.add(groups[-1])
    # The names of a use clause after the first: use qsim.queue_types.all,
    # qsim.waiting_token_fifo_adt.all.
    for clause in re.finditer(r'\buse\s+([^;]*,[^;]*);', text):
      for item in clause.group(1).split(',')[1:]:
        m = re.fullmatch(r'\s*' + ID + r'\s*\.\s*' + ID + r'(?:\s*\..*)?',
                         item, re.S)
        if m and m.group(1) not in LIBRARIES and m.group(2) != 'all':
          self.needs.add(m.group(2))
          if m.group(1) != 'work':
            self.far_needs.add(m.group(2))
    # A unit named through a library the file declares, outside a use
    # clause or after its first name: qsim.qsim_types.token_type,
    # use qsim.qsim_types.all, random.random.all.
    for lib in libraries - set(LIBRARIES) - {'work'}:
      for m in re.finditer(r'(?<![.\w])' + re.escape(lib) + r'\s*\.\s*' + ID,
                           text):
        if m.group(1) != 'all':
          self.needs.add(m.group(1))
          self.far_needs.add(m.group(1))
    # Under `use work.all` a unit of the directory is named by its bare
    # name (util.integer_list_t): the prefixes of the file's selected
    # names, each with what is selected from it.  The directory decides
    # which are units: a file that declares the prefix and the suffix.
    self.prefixes = {}
    if re.search(r'\buse\s+work\s*\.\s*all\b', text):
      for m in re.finditer(r'(?<![.\w])' + ID + r'\s*\.\s*' + ID, text):
        if m.group(1) not in libraries | set(LIBRARIES) | {'work'}:
          self.prefixes.setdefault(m.group(1), set()).add(m.group(2))
    self.items = set(re.findall(
        r'\b(?:type|subtype|constant|signal|variable|function|procedure|'
        r'component|alias|attribute|package)\s+' + ID, text))
    self.needs -= self.declares
    self.far_needs -= self.declares
    # Not a name the file declares itself: a label, an object, a record.
    own = set(re.findall(ID + r'\s*(?:,[^;:()]*)?:(?!=)', text)) | self.items
    for unit in self.declares | self.needs | own:
      self.prefixes.pop(unit, None)


def closeness(a, b):
  """How alike two file names are: the digits they share, then the prefix."""
  da, db = re.findall(r'\d+', a), re.findall(r'\d+', b)
  prefix = len(os.path.commonprefix([a, b]))
  return (len(set(da) & set(db)), prefix)


def series(name):
  """A file name without its last number: ch_08_fg_08_07.vhd is one of
  the ch_08_fg_08_*.vhd."""
  return re.sub(r'\d+(?=\D*$)', '#', name)


def closest(name, providers):
  """The provider whose file name is closest to `name`.

  Among equally close ones of the series of `name` itself, the last that
  precedes it, when the series is a numbered part of a numbered whole: a
  book's examples build on the latest one before them (ch_08_fg_08_07.vhd
  uses the cpu_types of ch_08_fg_08_06.vhd, not of ch_08_fg_08_01.vhd).
  Tests numbered in one flat list (tc838.vhd, issue569.vhd) have nothing
  to do with their neighbours.  Else the first of the equally close ones.
  """
  best = max(providers, key=lambda f: closeness(f, name))
  mine = series(name)
  if not re.search(r'\d', mine):
    return best
  tied = [f for f in providers
          if closeness(f, name) == closeness(best, name) and
          series(f) == mine and f < name]
  return max(tied) if tied else best


def script_order(script, files):
  """The files a testsuite.sh names, in order, in groups split by `clean`."""
  with open(script, errors='replace') as f:
    text = f.read()
  stems = {}
  for name in files:
    stems.setdefault(os.path.splitext(name)[0], name)
  # `for t in a b; do analyze $t.vhdl` names its files by their stems.
  by_stem = re.search(r'\$\{?\w+\}?\.vhdl?\b', text) is not None
  groups = [[]]
  for line in text.splitlines():
    line = line.split('#', 1)[0]
    for word in re.findall(r'[\w.+-]+', line):
      if word == 'clean':
        groups.append([])
      elif word in files:
        groups[-1].append(word)
      elif by_stem and word in stems:
        groups[-1].append(stems[word])
  return [g for g in groups if g]


def read_order(path):
  order = {}
  if not os.path.exists(path):
    return order
  with open(path) as f:
    for line in f:
      dirpath, _, rest = line.partition(':')
      order[dirpath] = [g.split() for g in rest.split('|')]
  return order


def latest_before(name, providers, groups):
  """The provider analyzed last before `name` in one group, or None."""
  best = None
  for g in groups:
    if name not in g:
      continue
    # Before the last analysis of `name`; a provider analyzed after it in
    # the same group still shares its library.
    last = len(g) - 1 - g[::-1].index(name)
    before = [(i, f) for i, f in enumerate(g) if f in providers and i < last]
    after = [(-i, f) for i, f in enumerate(g) if f in providers and i > last]
    cand = max(before) if before else (max(after) if after else None)
    if cand and (best is None or before):
      best = cand[1]
  return best


def nearest(cur, files):
  """Of `files`, those of the directory closest to the one of `cur`."""
  here = os.path.dirname(cur)

  def distance(f):
    rel = os.path.relpath(os.path.dirname(f) or '.', here or '.')
    return (rel.count('..'), len(rel.split(os.sep)))

  best = min(distance(f) for f in files)
  return [f for f in files if distance(f) == best]


def verilog_modules(path):
  """The modules a Verilog file declares, as VHDL names them."""
  with open(path, errors='replace') as f:
    text = re.sub(r'//[^\n]*', ' ', f.read())
  return {m.lower()
          for m in re.findall(r'\b(?:module|primitive)\s+(\w+)', text)}


def companions(name, sources, groups, have=()):
  """The files to compile before `name`, in order.

  `sources` holds the files of the directory by name and, by their relative
  path, those of the other directories of the test.  A file of another
  directory is taken only for a unit named through a library other than
  work, and for what such a file needs in turn.  `have` names the units
  the entry has without them: the modules of its Verilog file.
  """
  chosen = []
  seen = {name}
  declared = set(sources[name].declares) | set(have)
  todo = [name]

  def take(f):
    seen.add(f)
    chosen.append(f)
    declared.update(sources[f].declares)
    todo.append(f)

  def candidates(cur, unit, table, far):
    found = [f for f in sorted(sources)
             if f not in seen and unit in table(sources[f])]
    local = [f for f in found
             if os.path.dirname(f) == os.path.dirname(cur)]
    if local or not far or not found:
      return local
    return nearest(cur, found)

  def belongs_elsewhere(f, cur, unit):
    # ch_15_ctrl-b.vhd completes the controller of ch_15_crtl.vhd, not the
    # one ch_13_fg_13_11.vhd declares: a body or an architecture goes with
    # the declaration whose file name is closest to its own, unless the
    # unit would be left without any.
    here = closeness(f, cur)
    return any(closeness(f, g) > here for g in sources
               if g != cur and g != f and unit in sources[g].declares and
               os.path.dirname(g) == os.path.dirname(cur))

  while todo and len(chosen) < MAX_FILES:
    cur = todo.pop(0)
    remote = os.path.dirname(cur) != ''
    # The bodies and architectures of the units this file declares, from
    # files that declare nothing this entry already has.
    for unit in sorted(sources[cur].declares):
      completers = [f for f in candidates(cur, unit, lambda x: x.completes,
                                          False)
                    if not sources[f].declares & declared]
      own = [f for f in completers if not belongs_elsewhere(f, cur, unit)]
      if own or unit in sources[cur].completes:
        completers = own
      pick = latest_before(name, completers, groups)
      for f in ([pick] if pick else completers):
        if f not in seen:
          take(f)
    for unit in sorted(sources[cur].needs | set(sources[cur].prefixes)):
      if unit in declared:
        continue
      providers = candidates(cur, unit, lambda x: x.declares,
                             remote or unit in sources[cur].far_needs)
      if unit not in sources[cur].needs:
        providers = [f for f in providers
                     if sources[f].items & sources[cur].prefixes[unit]]
      # entity work.reg4(behav): of the files that declare reg4, the ones
      # that have that architecture, in the file itself or in one that
      # completes it.
      for entity, arch in sorted(sources[cur].named_archs):
        if entity != unit or len(providers) < 2:
          continue
        having = [f for f in providers
                  if (entity, arch) in sources[f].archs or
                  any((entity, arch) in sources[g].archs and
                      not belongs_elsewhere(g, f, entity)
                      for g in candidates(f, entity, lambda x: x.completes,
                                          False))]
        if having:
          providers = having
      if providers:
        take(latest_before(name, providers, groups) or
             closest(name, providers))
  return chosen[:MAX_FILES]


def test_root(top, dirpath):
  """The directory of one test: the first level below `top`."""
  rel = os.path.relpath(dirpath, top)
  if rel == '.':
    return dirpath
  return os.path.join(top, rel.split(os.sep)[0])


def entries(top, order):
  parsed = {}  # every VHDL file below top, by path

  def source(path):
    if path not in parsed:
      parsed[path] = Source(path)
    return parsed[path]

  roots = {}  # the VHDL files of each test

  def files_of(root):
    if root not in roots:
      roots[root] = [os.path.join(d, n) for d, _, fs in os.walk(root)
                     for n in fs if os.path.splitext(n)[1].lower() in VHDL]
    return roots[root]

  for dirpath, dirnames, filenames in os.walk(top):
    dirnames.sort()
    names = set(filenames)
    vhdl = sorted(n for n in filenames
                  if os.path.splitext(n)[1].lower() in VHDL)
    sources = {n: source(os.path.join(dirpath, n)) for n in vhdl}
    if any(sources[n].far_needs for n in vhdl):
      for path in files_of(test_root(top, dirpath)):
        if os.path.dirname(path) != dirpath:
          rel = os.path.relpath(path, dirpath).replace(os.sep, '/')
          sources[rel] = source(path)
    for name in vhdl:
      if sources[name].psl:
        continue
      stem = os.path.splitext(name)[0]
      verilog = [stem + e for e in VERILOG if stem + e in names]
      have = set()
      for v in verilog:
        have |= verilog_modules(os.path.join(dirpath, v))
      files = companions(name, sources,
                         order.get(dirpath.replace(os.sep, '/'), []),
                         have) + [name]
      files += verilog
      yield dirpath.replace(os.sep, '/'), name, files


def main():
  parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
  parser.add_argument('dirs', nargs='+')
  parser.add_argument('--batch', default='batch.txt')
  parser.add_argument('--order', default='order.txt')
  parser.add_argument('--testsuite', metavar='DIR',
                      help='the upstream testsuite directory: write the '
                      'order file from its testsuite.sh scripts')
  args = parser.parse_args()
  if args.testsuite:
    lines = []
    for top in args.dirs:
      for dirpath, dirnames, filenames in os.walk(top):
        dirnames.sort()
        rel = dirpath.replace(os.sep, '/')
        script = os.path.join(args.testsuite, rel, 'testsuite.sh')
        vhdl = {n for n in filenames
                if os.path.splitext(n)[1].lower() in VHDL}
        if not vhdl or not os.path.exists(script):
          continue
        groups = script_order(script, vhdl)
        if groups:
          lines.append(rel + ': ' + ' | '.join(' '.join(g) for g in groups))
    with open(args.order, 'w', newline='\n') as out:
      out.write('\n'.join(lines) + '\n')
    print(f'{args.order}: {len(lines)} directories')
  order = read_order(args.order)
  count = 0
  with open(args.batch, 'w', newline='\n') as out:
    for top in args.dirs:
      for dirpath, name, files in entries(top, order):
        out.write(f'-cd {dirpath} {OPTIONS} {" ".join(files)}'
                  f' -l {name}.log\n')
        count += 1
  print(f'{args.batch}: {count} entries')


if __name__ == '__main__':
  main()
