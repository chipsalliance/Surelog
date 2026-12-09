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
compiled on its own through the VHDL -> UHDM builder.  A Verilog file with
the same stem next to it (nvc's mixed-language tests: mixed1.vhd +
mixed1.v) is compiled in the same entry.  Directories and files are sorted,
so the batch, and therefore the golden log, does not depend on the file
system's order.
"""

import argparse
import os

OPTIONS = '-parse -nocache -nobuiltin -nonote -noinfo -elabuhdm'
VHDL = ('.vhd', '.vhdl')
VERILOG = ('.v', '.sv')


def entries(top):
  for dirpath, dirnames, filenames in os.walk(top):
    dirnames.sort()
    names = set(filenames)
    for name in sorted(filenames):
      stem, ext = os.path.splitext(name)
      if ext.lower() not in VHDL:
        continue
      files = [name] + [stem + e for e in VERILOG if stem + e in names]
      yield dirpath.replace(os.sep, '/'), files


def main():
  parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
  parser.add_argument('dirs', nargs='+')
  parser.add_argument('--batch', default='batch.txt')
  args = parser.parse_args()
  count = 0
  with open(args.batch, 'w', newline='\n') as out:
    for top in args.dirs:
      for dirpath, files in entries(top):
        out.write(f'-cd {dirpath} {OPTIONS} {" ".join(files)}'
                  f' -l {files[0]}.log\n')
        count += 1
  print(f'{args.batch}: {count} entries')


if __name__ == '__main__':
  main()
