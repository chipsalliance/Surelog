#!/usr/bin/env python3
# Copyright 2026 The Surelog Authors.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#      http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Summarizes an include-what-you-use report (iwyu_tool's default output).

  iwyu-summary.py REPORT ROOT [CHANGED_LINES]

Prints, for every file of ROOT/src and ROOT/include/Surelog that IWYU has
findings for, the includes and declarations it would add and remove, then
the totals.

CHANGED_LINES, a file of `<path relative to ROOT> <first> <last>` lines (the
lines a change adds or modifies), gates the change: it exits 1 when IWYU
would remove an include or a declaration on one of those lines -- an unused
include the change brings -- or when a changed file did not compile under
IWYU.  The findings the tree already has are reported, not gated.
"""

import collections
import os
import re
import sys

ADD_RE = re.compile(r'^(.*) should add these lines:$')
REMOVE_RE = re.compile(r'^(.*) should remove these lines:$')
LINES_RE = re.compile(r'//\s*lines (\d+)-(\d+)\s*$')
ERROR_RE = re.compile(r'^(.*?):(\d+):\d+: (?:fatal )?error: ')


def parse(report):
  """({file: set of lines to add}, {file: {line to remove: {(first, last)}}},
  [(file, line, error)])."""
  adds = collections.defaultdict(set)
  removes = collections.defaultdict(lambda: collections.defaultdict(set))
  errors = []
  current = None
  with open(report, encoding='utf-8', errors='replace') as f:
    for raw in f:
      line = raw.rstrip('\n')
      m = ERROR_RE.match(line)
      if m:
        errors.append((os.path.realpath(m.group(1)), int(m.group(2)), line))
        continue
      m = ADD_RE.match(line)
      if m:
        current = adds[os.path.realpath(m.group(1))]
        continue
      m = REMOVE_RE.match(line)
      if m:
        current = removes[os.path.realpath(m.group(1))]
        continue
      if not line.strip() or line.startswith('The full include-list') \
         or line == '---' or line.startswith('('):
        current = None
        continue
      if current is None:
        continue
      text = re.sub(r'\s*//.*$', '', line).strip()
      if isinstance(current, set):
        current.add(text)
      else:
        span = LINES_RE.search(line)
        current[text].add((int(span.group(1)), int(span.group(2)))
                          if span else (0, 0))
  return adds, removes, errors


def changed_lines(path, root):
  """{file: [(first, last)]} of CHANGED_LINES."""
  changed = collections.defaultdict(list)
  with open(path) as f:
    for line in f:
      parts = line.split()
      if len(parts) == 3:
        changed[os.path.realpath(os.path.join(root, parts[0]))].append(
            (int(parts[1]), int(parts[2])))
  return changed


def main():
  if len(sys.argv) not in (3, 4):
    print(__doc__)
    return 2
  report, root = sys.argv[1], os.path.realpath(sys.argv[2])
  own = (os.path.join(root, 'src') + os.sep,
         os.path.join(root, 'include', 'Surelog') + os.sep)
  adds, removes, errors = parse(report)
  files = sorted(p for p in set(adds) | set(removes)
                 if p.startswith(own) and (adds.get(p) or removes.get(p)))
  nadd = nremove = 0
  for path in files:
    a, r = adds.get(path, set()), removes.get(path, {})
    nadd += len(a)
    nremove += len(r)
    print(f'{os.path.relpath(path, root)}: +{len(a)} -{len(r)}')
    for text in sorted(a):
      print(f'    + {text}')
    for text in sorted(r):
      print(f'    {text}')
  print(f'IWYU: {len(files)} files with findings, {nadd} includes or '
        f'declarations to add, {nremove} to remove.')
  if errors:
    print(f'IWYU: {len(errors)} compiler errors:')
    for _, _, e in errors[:20]:
      print(f'  {e}')
  if len(sys.argv) == 3:
    return 0

  changed = changed_lines(sys.argv[3], root)

  def touched(path, first, last):
    return any(first <= b and a <= last for a, b in changed.get(path, []))

  failing = []
  for path in sorted(changed):
    for text, spans in sorted(removes.get(path, {}).items()):
      for first, last in sorted(spans):
        if touched(path, first, last):
          what = text[2:] if text.startswith('- ') else text
          failing.append(f'{os.path.relpath(path, root)}:{first}: '
                         f'unused: {what}')
          break
    for epath, eline, e in errors:
      if epath == path:
        failing.append(f'{os.path.relpath(path, root)}:{eline}: does not '
                       f'compile under IWYU: {e}')
        break
  if failing:
    print('\nIWYU findings on the lines this change adds:')
    for f in failing:
      print(f'  {f}')
    return 1
  print(f'No IWYU finding on the lines this change adds '
        f'({len(changed)} files).')
  return 0


if __name__ == '__main__':
  sys.exit(main())
