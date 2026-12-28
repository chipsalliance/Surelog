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

A script that analyzes files of its subdirectories into work (gna/issue2626:
src/SDCard/*.vhd, src/Example_Design/*.vhd, sim/*.vhd) builds one design
of them: their entries take each other's units as those of one directory.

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

Libraries.  With --testsuite, libraries.txt records the files each script
analyzes into a library other than work (analyze --work=osvvm
OSVVM/NamePkg.vhd, GHDL_STD_FLAGS=--work=test); such a test gets one
library map per library beside its directory (gna/issue317.osvvm.map:
library osvvm issue317/OSVVM/NamePkg.vhd, ...;), and an entry that compiles
one of those files is given the maps of its test with -map.  The maps are
beside the test, not in it: Surelog reads the .map files of the directory
an entry runs in when the entry gives none, and a map path cannot go up
with `..`.  A unit named through a library that the test does not declare
(use osvvm.RandomPkg.all in a test that ships no OSVVM) comes from the copy
of that library in third_party/tests/VhdlLibs: the entry is given the
VhdlLibs maps of the files it needs, which compile them, and does not list
them.

Standards.  With --testsuite, standards.txt records each file a script
analyzes under a standard before VHDL-2008 (GHDL's default is VHDL-93, as
`analyze --std=87 reserved4.vhdl` or GHDL_STD_FLAGS=--std=02 sets it) that
uses a word a later standard reserves (signal context : bit; in a VHDL-93
file): its entry gets that standard with --std=, under which Surelog lexes
the word as an identifier.  Every other entry is analyzed as VHDL-2019.

A file of EXCLUDED is neither an entry nor a companion: its test's script
never analyzes it, and what it needs cannot be supplied.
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
# The packages of the IEEE library: a unit of ieee named otherwise is one a
# test's script puts there itself (gna/issue521: analyze --work=ieee pkg.vhdl).
IEEE_PACKAGES = {
    'std_logic_1164', 'std_logic_textio', 'numeric_bit', 'numeric_std',
    'numeric_bit_unsigned', 'numeric_std_unsigned', 'math_real',
    'math_complex', 'fixed_float_types', 'fixed_generic_pkg', 'fixed_pkg',
    'float_generic_pkg', 'float_pkg', 'vital_timing', 'vital_primitives',
    'vital_memory', 'std_logic_arith', 'std_logic_unsigned',
    'std_logic_signed', 'std_logic_misc', 'numeric_std_signed', 'all',
}
# Files that are neither entries nor companions: the upstream test script
# never analyzes them, and what they need cannot be supplied.  By path
# relative to the suite.
EXCLUDED = {
    # PoC's UART with FIFOs, never analyzed by the test: it instantiates
    # PoC.fifo_cc_got and PoC.sync_Bits, which the test's PoC snapshot
    # (PoC 35f7f6cc, 2015-08-25) does not have, and under the test's
    # ML505 board configuration sync_Bits is sync_Bits_Xilinx, built of
    # Xilinx UniSim primitives that cannot be redistributed.
    'gna/bug019/PoC/src/io/uart/uart_fifo.vhdl',
    # The script's loop analyzes bug_tb, bug_tb3, bug_tb4 and bug_tb5 only:
    # bug_tb1 instantiates work.CslTbStreamGenPkg, which no file declares,
    # and reads the generic type DAT_G outside the entity that declares it.
    'gna/issue2690/bug_tb1.vhdl',
}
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
    # The pathname of an external name (<<constant @work.pack.foo :
    # integer>>) names an object of the elaborated design, which its file
    # does not need to compile: nvc analyzes parse/external.vhd alone, and
    # it was given error8.vhd, one of ten files declaring a `pack`.  Its
    # subtype indication is analyzed with the file, and kept.
    text = re.sub(r'<<[^:>]*:(.*?)>>', r' \1 ', text, flags=re.S)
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
          if groups[0] == 'ieee' and groups[1] not in IEEE_PACKAGES:
            self.needs.add(groups[1])
            self.far_needs.add(groups[1])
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
    # By library: the ones the test does not declare come from the copy of
    # the library in VhdlLibs (lib_needs['osvvm'] = {'alertlogpkg'}).
    self.lib_needs = {}
    for lib in libraries - set(LIBRARIES) - {'work'}:
      for m in re.finditer(r'(?<![.\w])' + re.escape(lib) + r'\s*\.\s*' + ID,
                           text):
        if m.group(1) != 'all':
          self.needs.add(m.group(1))
          self.far_needs.add(m.group(1))
          self.lib_needs.setdefault(lib, set()).add(m.group(1))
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
  """The files a testsuite.sh names, in order, in groups split by `clean`.

  `files` holds the files of the script's directory by name, and the ones
  of its subdirectories that the script analyzes into work by their path
  relative to it (analyze src/SDCard/sdcard_cmd.vhd sim/tb_sdcard.vhd).
  """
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
    for path in re.findall(r'[\w./+-]+', line):
      if path in files:
        groups[-1].append(path)
        continue
      for word in path.split('/'):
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


# A library name a script gives that names a library: not GHDL's own
# tests of malformed names (--work=wr__k, --work=\wrk\).
LIBRARY_NAME = re.compile(r'[a-z][a-z0-9]*(?:_[a-z0-9]+)*')


def script_libraries(script, files):
  """The files a testsuite.sh analyzes into a library other than work.

  `analyze --work=osvvm OSVVM/NamePkg.vhd`, `$GHDL -c --work=liba liba.vhdl
  --work=work ent.vhdl`, or every analysis after `GHDL_STD_FLAGS=...
  --work=mylib` until the flags change.  `files` holds the VHDL files below
  the script's directory, by their path relative to it.  Returns
  {file: library}; std is not remapped.  A file of the script's own put in
  ieee (gna/issue521: `analyze --work=ieee pkg.vhdl`) joins the IEEE
  library beside its standard packages.  A file the script expects to fail
  analysis (`analyze_failure --work=bugtests testbench.vhdl`) does not enter
  a library other files make up.
  """
  with open(script, errors='replace') as f:
    text = re.sub(r'\\\n', ' ', f.read())
  default = None
  libs = {}
  fails = {}
  for line in text.splitlines():
    line = line.split('#', 1)[0]
    m = re.search(r'\bGHDL_STD_FLAGS=("[^"]*"|\'[^\']*\'|\S*)', line)
    if m:
      w = re.search(r'--work=([^\s"\']*)', m.group(1))
      default = w.group(1).lower() if w else None
      continue
    failing = re.match(r'\s*analyze_failure\b', line) is not None
    lib = default
    for word in re.findall(r'[^\s"\']+', line):
      if word.startswith('--work='):
        lib = word[len('--work='):].lower()
      elif word in files:
        if (lib and LIBRARY_NAME.fullmatch(lib) and
            lib not in ('std', 'work')):
          (fails if failing else libs)[word] = lib
  # A file expected to fail analysis is left out of a library the script
  # builds of other files: a map compiles all its files, into every entry
  # of the test.  The library of nothing else (gna/issue652's clock) keeps
  # it: there it is the subject of the test.
  for f, lib in fails.items():
    if f not in libs and lib not in libs.values():
      libs[f] = lib
  return libs


# The words each standard reserves that the one before does not (LRM-93
# 13.9, LRM-2002, LRM-2008 15.10), by GHDL's --std= spelling.  PSL's words
# are identifiers in Surelog already.
ADDED_RESERVED = (
    ('93', {'group', 'impure', 'inertial', 'literal', 'postponed', 'pure',
            'reject', 'rol', 'ror', 'shared', 'sla', 'sll', 'sra', 'srl',
            'unaffected', 'xnor'}),
    ('02', {'protected'}),
    ('08', {'context', 'default', 'force', 'parameter', 'property',
            'release', 'sequence', 'vunit'}),
)
STANDARDS = ('87', '93', '02', '08')


def later_reserved(std):
  """The words standards after `std` (87, 93, 93c, 00, 02) reserve."""
  std = {'93c': '93', '00': '02'}.get(std, std)
  if std not in STANDARDS:
    return set()
  return set().union(*(w for y, w in ADDED_RESERVED
                       if STANDARDS.index(y) > STANDARDS.index(std)))


def words_of(path):
  """The lowercase words of a VHDL file outside its comments, strings and
  extended identifiers."""
  with open(path, errors='replace') as f:
    text = f.read()
  text = re.sub(r'--[^\n]*|/\*.*?\*/|"(?:[^"\n]|"")*"|\\[^\\\n]*\\', ' ',
                text, flags=re.S)
  return set(w.lower() for w in re.findall(r'[A-Za-z][A-Za-z0-9_]*', text))


def script_standards(script, dirpath, files):
  """{file: std} of the files a testsuite.sh analyzes under a standard
  before VHDL-2008 that use a word a later one reserves (its last
  successful analysis of the file).  GHDL's default
  is --std=93; GHDL_STD_FLAGS=--std=XX changes it for the analyses that
  follow, --std=XX on one command for that one."""
  with open(script, errors='replace') as f:
    text = re.sub(r'\\\n', ' ', f.read())
  default = '93'
  out = {}
  for line in text.splitlines():
    line = line.split('#', 1)[0]
    m = re.search(r'\bGHDL_STD_FLAGS=("[^"]*"|\'[^\']*\'|\S*)', line)
    if m:
      v = re.search(r'--std=(\w+)', m.group(1))
      default = v.group(1) if v else '93'
      continue
    # The analyses the script expects to succeed: analyze_failure under
    # VHDL-93 of a file valid in VHDL-2008 (gna/issue38) is not its
    # standard.
    if not re.match(r'\s*analyze\s', line):
      continue
    std = default
    for word in re.findall(r'[^\s"\']+', line):
      if word.startswith('--std='):
        std = word[len('--std='):]
      elif word in files:
        if later_reserved(std) & words_of(os.path.join(dirpath, word)):
          out[word] = std
        else:
          out.pop(word, None)
  return out


def read_standards(path):
  """standards.txt: `<dir>: <std>=<file> ...`, the --std of a script."""
  stds = {}
  if not os.path.exists(path):
    return stds
  with open(path) as f:
    for line in f:
      dirpath, _, rest = line.partition(':')
      stds[dirpath] = dict(reversed(w.split('=', 1)) for w in rest.split())
  return stds


def read_libraries(path):
  """libraries.txt: `<dir>: <library>=<file> ...`, the --work of a script."""
  libs = {}
  if not os.path.exists(path):
    return libs
  with open(path) as f:
    for line in f:
      dirpath, _, rest = line.partition(':')
      libs[dirpath] = dict(reversed(w.split('=', 1)) for w in rest.split())
  return libs


def map_of(dirpath, library):
  """The map of one library of the test of a script directory:
  gna/issue317, osvvm -> gna/issue317.osvvm.map, beside the test, so that
  it names the test's files without `..` and is in no directory an entry
  runs in (Surelog reads the .map files of the directory it runs in when an
  entry gives none)."""
  return f'{dirpath.rstrip("/")}.{library}.map'


def sv_keywords():
  """The SystemVerilog keywords: the lexer of a library map takes a file
  name for one (config.vhdl is `config` `.` `vhdl`)."""
  lexer = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..',
                       'grammar', 'SV3_1aLexer.g4')
  with open(lexer) as f:
    return set(re.findall(r"^\s*[A-Z_0-9]+\s*:\s*'([a-z_0-9$]+)'\s*;",
                          f.read(), re.M))


def map_spec(relpath, keywords):
  """The path of a file as a library map can spell it.

  A path in a map is a sequence of identifiers, `/`, `.`, `*` and `?`: a
  keyword (config.vhdl), a number (codec-2008p.vhd) or any other character
  (ch_19_ds-qn.vhd) breaks it, so each of them is written as `?`, which
  matches one character of a file name: ?onfig.vhdl, codec?????p.vhd.
  """
  out = []
  i = 0
  while i < len(relpath):
    c = relpath[i]
    if c.isalpha() or c == '_':
      word = re.match(r'[A-Za-z_][A-Za-z0-9_$]*', relpath[i:]).group(0)
      if word in keywords:
        out.append('?')
        i += 1  # the rest of the word is read again
        continue
      out.append(word)
      i += len(word)
    elif c in '/.*':
      out.append(c)
      i += 1
    else:
      out.append('?')
      i += 1
  return ''.join(out)


def spec_regex(spec):
  """A map path as Surelog matches it: `?` is one character of a name."""
  return re.compile(re.escape(spec).replace(r'\?', r'[a-zA-Z0-9_\-.]')
                    .replace(r'\*', r'[^/]*'))


def write_map(path, files):
  """A library map: one line per library, its files relative to the map."""
  base = os.path.dirname(path)
  keywords = sv_keywords()
  below = [os.path.relpath(os.path.join(d, n), base).replace(os.sep, '/')
           for d, _, fs in os.walk(base) for n in fs]
  by_lib = {}
  for f, lib in files.items():
    rel = os.path.relpath(f, base).replace(os.sep, '/')
    spec = map_spec(rel, keywords)
    rx = spec_regex(spec)
    if [g for g in below if rx.fullmatch(g)] != [rel]:
      raise SystemExit(f'{path}: {spec} does not name {rel} alone')
    by_lib.setdefault(lib, []).append(spec)
  with open(path, 'w', newline='\n') as out:
    for lib in sorted(by_lib):
      out.write(f'library {lib} {", ".join(sorted(by_lib[lib]))};\n')


def read_map(path):
  """{file path: library} of a library map."""
  files = {}
  base = os.path.dirname(path)
  below = [os.path.relpath(os.path.join(d, n), base).replace(os.sep, '/')
           for d, _, fs in os.walk(base) for n in fs]
  with open(path) as f:
    text = re.sub(r'//[^\n]*', ' ', f.read())
  for m in re.finditer(r'\blibrary\s+(\w+)\s+([^;]+);', text):
    for spec in m.group(2).split(','):
      rx = spec_regex(spec.strip())
      for rel in below:
        if rx.fullmatch(rel):
          files[os.path.normpath(os.path.join(base, rel))] = (
              m.group(1).lower())
  return files


class ExternalLibraries:
  """The VhdlLibs copies of the libraries the suites use and do not ship.

  Each VhdlLibs/<library>/*.map names the files of one part of a library
  (vunit.map: the core VUnit library; vunit_vc.map: its verification
  components); an entry that names a unit one of them declares, and that
  its own test does not, is given that map and the maps of what those
  files need in turn, and not the files: the map compiles them.
  """

  def __init__(self, root):
    self.files = {}  # path -> (library, map)
    if os.path.isdir(root):
      for lib in sorted(os.listdir(root)):
        d = os.path.join(root, lib)
        if not os.path.isdir(d):
          continue
        for n in sorted(os.listdir(d)):
          if n.endswith('.map'):
            m = os.path.join(d, n)
            for f, library in read_map(m).items():
              self.files[f] = (library, m)
    self.libraries = {lib for lib, _ in self.files.values()}

  def sources(self, libraries, source):
    """{path: Source} of the files of `libraries` and of the libraries
    their files name, transitively."""
    todo = set(libraries) & self.libraries
    done = set()
    out = {}
    while todo:
      lib = todo.pop()
      done.add(lib)
      for f, (library, _) in self.files.items():
        if library == lib:
          out[f] = source(f)
          todo |= (set(out[f].lib_needs) & self.libraries) - done
    return out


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


def companions(name, sources, groups, have=(), work=(), external=None):
  """The files to compile before `name`, in order.

  `sources` holds the files of the directory by name and, by their relative
  path, those of the other directories of the test.  A file of another
  directory is taken only for a unit named through a library other than
  work, and for what such a file needs in turn, unless it is in `work`: the
  files of other directories that the test's script analyzes into work
  with the directory's own.  `have` names the units the entry has without
  them: the modules of its Verilog file.  `external` maps the libraries
  that come from VhdlLibs to the files that supply them: a unit named
  through one of them (use osvvm.MemoryPkg.all) is taken from there, not
  from a file of the test that declares a unit of that name in work.
  """
  external = external or {}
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
    if external:
      supplied = {f for lib, files in external.items()
                  if unit in sources[cur].lib_needs.get(lib, ())
                  for f in files}
      if supplied & set(found):
        found = [f for f in found if f in supplied]
    local = [f for f in found
             if os.path.dirname(f) == os.path.dirname(cur) or
             (f in work and (cur in work or not os.path.dirname(cur)))]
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


def script_groups(top, dirpath, order):
  """The analysis groups of the script that analyzes the files of
  `dirpath`, and the files of other directories it analyzes into work with
  them, by their path relative to `dirpath`.

  The script is the one of the directory itself or, when it has none, of
  the nearest directory above it in the same test whose script names the
  files of its subdirectories (gna/issue2626 analyzes src/SDCard/*.vhd,
  src/Example_Design/*.vhd and sim/*.vhd into one library).
  """
  here = dirpath.replace(os.sep, '/')
  root = test_root(top, dirpath).replace(os.sep, '/')
  d = here
  while True:
    groups = order.get(d)
    if groups and (d == here or
                   any(f.startswith(os.path.relpath(here, d) + '/')
                       for g in groups for f in g)):
      break
    if d == root or '/' not in d:
      return order.get(here, []), set()
    d = d.rsplit('/', 1)[0]
  rel = [[os.path.relpath(os.path.join(d, f), here).replace(os.sep, '/')
          for f in g] for g in groups]
  work = {f for g in rel for f in g if '/' in f}
  return rel, work


def entries(top, order, libraries=None, external=None):
  """(directory, file, files, maps) of each entry below `top`.

  `libraries` holds the files each test's script analyzes into a library
  other than work, by script directory; an entry with one of them is
  given the map of its library (map_of).  `external` holds the VhdlLibs libraries.
  """
  libraries = libraries or {}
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

  # The files a script maps, by their path, with the maps of their test:
  # all of them, as the script builds all its libraries; a map compiles
  # all its files, and they may need another library of the test
  # (issue317's test library needs its osvvm and poc).
  mapped = {}
  for scriptdir, files in libraries.items():
    maps = {map_of(scriptdir, lib) for lib in files.values()}
    for f in files:
      mapped[os.path.normpath(os.path.join(scriptdir, f))] = maps

  for dirpath, dirnames, filenames in os.walk(top):
    dirnames.sort()
    names = set(filenames)
    vhdl = sorted(n for n in filenames
                  if os.path.splitext(n)[1].lower() in VHDL)
    vhdl = [n for n in vhdl
            if os.path.join(dirpath, n).replace(os.sep, '/') not in EXCLUDED]
    sources = {n: source(os.path.join(dirpath, n)) for n in vhdl}
    groups, work = script_groups(top, dirpath, order)
    for rel in work:
      if rel not in sources:
        sources[rel] = source(os.path.normpath(os.path.join(dirpath, rel)))
    if any(sources[n].far_needs for n in vhdl):
      for path in files_of(test_root(top, dirpath)):
        if path.replace(os.sep, '/') in EXCLUDED:
          continue
        if os.path.dirname(path) != dirpath:
          rel = os.path.relpath(path, dirpath).replace(os.sep, '/')
          sources[rel] = source(path)
    # The libraries the test names and does not declare the units of:
    # from VhdlLibs.
    supplied = {}  # the files of each library that comes from VhdlLibs
    if external and any(src.lib_needs for src in sources.values()):
      declared = set()
      for path in files_of(test_root(top, dirpath)):
        declared |= source(path).declares
      missing = {lib for src in list(sources.values())
                 for lib, units in src.lib_needs.items() if units - declared}
      for path, src in sorted(external.sources(missing, source).items()):
        rel = os.path.relpath(path, dirpath).replace(os.sep, '/')
        sources[rel] = src
        supplied.setdefault(external.files[path][0], set()).add(rel)
    for name in vhdl:
      if sources[name].psl:
        continue
      stem = os.path.splitext(name)[0]
      verilog = [stem + e for e in VERILOG if stem + e in names]
      have = set()
      for v in verilog:
        have |= verilog_modules(os.path.join(dirpath, v))
      files = companions(name, sources, groups, have, work,
                         supplied) + [name]
      maps = set()
      kept = []
      for f in files:
        path = os.path.normpath(os.path.join(dirpath, f))
        if external and path in external.files:
          maps.add(external.files[path][1])  # the map compiles it
          continue
        if path in mapped:
          maps |= mapped[path]
        kept.append(f)
      maps = sorted(os.path.relpath(m, dirpath).replace(os.sep, '/')
                    for m in maps)
      yield dirpath.replace(os.sep, '/'), name, kept + verilog, maps


def main():
  parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
  parser.add_argument('dirs', nargs='+')
  parser.add_argument('--batch', default='batch.txt')
  parser.add_argument('--order', default='order.txt')
  parser.add_argument('--libraries', default='libraries.txt')
  parser.add_argument('--standards', default='standards.txt')
  parser.add_argument('--vhdl-libs', metavar='DIR', default=os.path.relpath(
      os.path.join(os.path.dirname(os.path.abspath(__file__)), '..',
                   'third_party', 'tests', 'VhdlLibs')),
                      help='the copies of the libraries the suites do not '
                      'ship (default: third_party/tests/VhdlLibs)')
  parser.add_argument('--testsuite', metavar='DIR',
                      help='the upstream testsuite directory: write the '
                      'order and libraries files from its testsuite.sh '
                      'scripts')
  args = parser.parse_args()
  if args.testsuite:
    lines = []
    lib_lines = []
    std_lines = []
    for top in args.dirs:
      for dirpath, dirnames, filenames in os.walk(top):
        dirnames.sort()
        rel = dirpath.replace(os.sep, '/')
        script = os.path.join(args.testsuite, rel, 'testsuite.sh')
        vhdl = {n for n in filenames
                if os.path.splitext(n)[1].lower() in VHDL}
        if not os.path.exists(script):
          continue
        below = {os.path.relpath(os.path.join(d, n), dirpath)
                 .replace(os.sep, '/')
                 for d, _, fs in os.walk(dirpath) for n in fs
                 if os.path.splitext(n)[1].lower() in VHDL}
        libs = script_libraries(script, below)
        stds = script_standards(script, dirpath, below)
        if stds:
          std_lines.append(rel + ': ' + ' '.join(
              f'{stds[f]}={f}' for f in sorted(stds)))
        if libs:
          lib_lines.append(rel + ': ' + ' '.join(
              f'{libs[f]}={f}' for f in sorted(libs)))
        # The files of its subdirectories the script analyzes into work:
        # one design across directories (gna/issue2626: src/ and sim/).
        work = {f for f in below if '/' in f and f not in libs}
        if not vhdl and not work:
          continue
        groups = script_order(script, vhdl | work)
        if groups:
          lines.append(rel + ': ' + ' | '.join(' '.join(g) for g in groups))
    with open(args.order, 'w', newline='\n') as out:
      out.write('\n'.join(lines) + '\n')
    print(f'{args.order}: {len(lines)} directories')
    if lib_lines:
      with open(args.libraries, 'w', newline='\n') as out:
        out.write('\n'.join(lib_lines) + '\n')
      print(f'{args.libraries}: {len(lib_lines)} directories')
    elif os.path.exists(args.libraries):
      os.remove(args.libraries)
    if std_lines:
      with open(args.standards, 'w', newline='\n') as out:
        out.write('\n'.join(std_lines) + '\n')
      print(f'{args.standards}: {len(std_lines)} directories')
    elif os.path.exists(args.standards):
      os.remove(args.standards)
  order = read_order(args.order)
  libraries = {d: f for d, f in read_libraries(args.libraries).items()
               if any(d == t or d.startswith(t.rstrip('/') + '/')
                      for t in args.dirs)}
  # The maps of the tests, beside them; a test that no longer has one
  # loses its map.
  maps = {map_of(d, lib) for d, files in libraries.items()
          for lib in files.values()}
  for top in args.dirs:
    for n in os.listdir(top):
      if n.endswith('.map') and os.path.join(top, n) not in maps:
        os.remove(os.path.join(top, n))
  for scriptdir, files in sorted(libraries.items()):
    for library in sorted(set(files.values())):
      write_map(map_of(scriptdir, library),
                {os.path.join(scriptdir, f): lib for f, lib in files.items()
                 if lib == library})
  standards = read_standards(args.standards)
  external = ExternalLibraries(args.vhdl_libs)
  count = 0
  with open(args.batch, 'w', newline='\n') as out:
    for top in args.dirs:
      for dirpath, name, files, maps in entries(top, order, libraries,
                                                external):
        options = OPTIONS + ''.join(f' -map {m}' for m in maps)
        std = standards.get(dirpath, {}).get(name)
        if std:
          options += f' --std={std}'
        out.write(f'-cd {dirpath} {options} {" ".join(files)}'
                  f' -l {name}.log\n')
        count += 1
  print(f'{args.batch}: {count} entries')


if __name__ == '__main__':
  main()
