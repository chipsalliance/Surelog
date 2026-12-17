#!/usr/bin/env python3
"""Run the nvc gate of the hand-written self-checking suites.

third_party/tests/Vhdl2019Cob: each variant named on a line of batch.txt is
analyzed with nvc (--std=2019; a `-vhdlcond NAME=VALUE` of the line becomes
nvc's `-D NAME=VALUE`), its top (the file's name up to `.cob`) is
elaborated and run for 1 ns, and every `check_<n>` port of the top must be
TRUE.  A testbench tb/<top>_tb.vhd[l], when there is one, then drives the
top's `in` ports with several values and asserts the checks; it must run to
its end.

tests/MixedLangCob: nvc cannot simulate SystemVerilog, so each test has a
VHDL-only oracle, golden.vhd, whose `-- nvc: <files>` line lists what to
analyze (a `--work=<lib>` token analyzes the files after it into <lib>).  Its top, <test>_golden, must run with every `check_<n>` port TRUE.

  scripts/check_vhdl_cob_hand.py [--nvc nvc] [name ...]
"""

import argparse
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
VHDL2019 = os.path.join(ROOT, 'third_party', 'tests', 'Vhdl2019Cob')
MIXED = os.path.join(ROOT, 'tests', 'MixedLangCob')


def nvc(exe, work, *args, timeout=300, lib='work'):
  try:
    r = subprocess.run([exe, '--std=2019', '-L', '.', f'--work={lib}'] +
                       list(args),
                       cwd=work, capture_output=True, text=True,
                       errors='replace', timeout=timeout)
  except subprocess.TimeoutExpired:
    return False, 'timeout'
  return r.returncode == 0, r.stdout + r.stderr


def checks(vcd):
  """{check port: value} of the top scope at the end of the run."""
  ids, values, depth = {}, {}, 0
  for line in open(vcd, errors='replace'):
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


def gate(exe, files, top, defines=(), tb=None):
  """None when the gate passes, else why it does not."""
  work = tempfile.mkdtemp()
  try:
    lib = 'work'
    for f in files + ([tb] if tb else []):
      if f.startswith('--work='):
        lib = f[len('--work='):]
        continue
      ok, out = nvc(exe, work, '-a', '--relaxed', *defines, f, lib=lib)
      if not ok:
        return f'nvc does not analyze {os.path.basename(f)}: ' + \
            out.strip()[-300:]
    ok, out = nvc(exe, work, '-e', top, '-r', '--stop-time=1ns',
                  '--exit-severity=failure', '--wave=checks.vcd',
                  '--format=vcd')
    if not ok:
      return 'nvc does not run it: ' + out.strip()[-300:]
    values = checks(os.path.join(work, 'checks.vcd'))
    if not values:
      return 'no check port'
    false = sorted(p for p, v in values.items() if not v)
    if false:
      return 'FALSE: ' + ' '.join(false)
    if tb:
      ok, out = nvc(exe, work, '-e', top + '_tb', '-r',
                    '--exit-severity=error')
      if not ok:
        return 'the testbench fails: ' + out.strip()[-300:]
    return None
  finally:
    shutil.rmtree(work, ignore_errors=True)


def cases():
  """(name, files, top, defines, testbench) of every hand-written case."""
  for line in open(os.path.join(VHDL2019, 'batch.txt')):
    args = shlex.split(line)
    if not args:
      continue
    cwd = os.path.join(VHDL2019, args[args.index('-cd') + 1])
    defines = []
    for i, a in enumerate(args):
      if a == '-vhdlcond':
        defines += ['-D', args[i + 1]]
    files = [os.path.join(cwd, a) for a in args
             if re.search(r'\.vhdl?$', a, re.I)]
    top = os.path.basename(files[-1]).split('.cob.')[0]
    tb = [os.path.join(VHDL2019, 'tb', top + '_tb' + x)
          for x in ('.vhd', '.vhdl')]
    tb = [t for t in tb if os.path.isfile(t)]
    yield (f'Vhdl2019Cob/{top}', files, top, defines,
           tb[0] if tb else None)
  for d in sorted(os.listdir(MIXED)):
    golden = os.path.join(MIXED, d, 'golden.vhd')
    if not os.path.isfile(golden):
      continue
    m = re.search(r'^-- nvc: (.*)$', open(golden).read(), re.M)
    files = [f if f.startswith('--') else os.path.join(MIXED, d, f)
             for f in m.group(1).split()]
    yield f'MixedLangCob/{d}', files, d + '_golden', [], None


def main():
  ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
  ap.add_argument('names', nargs='*', help='substrings of the cases to run')
  ap.add_argument('--nvc', default=shutil.which('nvc'))
  args = ap.parse_args()
  if not args.nvc:
    sys.exit('nvc not found')
  failed = 0
  for name, files, top, defines, tb in cases():
    if args.names and not any(n in name for n in args.names):
      continue
    why = gate(args.nvc, files, top, defines, tb)
    print(f'{name}: ' + (why or ('ok, testbench ok' if tb else 'ok')))
    failed += why is not None
  sys.exit(1 if failed else 0)


if __name__ == '__main__':
  main()
