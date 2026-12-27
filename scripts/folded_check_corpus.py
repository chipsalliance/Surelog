#!/usr/bin/env python3
"""Per-kind counts of -checkfolded over a corpus of designs.

Each design is a directory holding dut.sv (as in uhdm2rtlil's test/), or a
.sv file given on the command line.  The table gives, for each kind, the
number of mismatches and the number of designs that have one.

  folded_check_corpus.py --surelog build/bin/surelog --work /tmp/fc \\
      ~/uhdm2rtlil/test
"""

import argparse
import concurrent.futures
import os
import re
import subprocess
import sys

SUMMARY = re.compile(r"\[NTE:UH0775\] Folded model check, (.+): (\d+)\.?$")


def designs(paths):
  out = []
  for p in paths:
    if os.path.isfile(p):
      out.append((os.path.splitext(os.path.basename(p))[0], p))
      continue
    for d in sorted(os.listdir(p)):
      f = os.path.join(p, d, 'dut.sv')
      if os.path.isfile(f):
        out.append((d, f))
  return out


def run(surelog, work, name, src, timeout):
  out = os.path.join(work, name)
  os.makedirs(out, exist_ok=True)
  cmd = [surelog, '-parse', '-nocache', '-noinfo', '-nobuiltin',
         '-checkfolded', src, '-o', out]
  try:
    r = subprocess.run(cmd, cwd=os.path.dirname(src), capture_output=True,
                       text=True, errors='replace', timeout=timeout)
    text = r.stdout
  except subprocess.TimeoutExpired:
    return name, None
  counts = {}
  for line in text.splitlines():
    m = SUMMARY.search(line)
    if m:
      counts[m.group(1)] = int(m.group(2))
  return name, counts if counts else None


def main():
  ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
  ap.add_argument('--surelog', required=True)
  ap.add_argument('--work', required=True, help='output directory')
  ap.add_argument('--jobs', type=int, default=4)
  ap.add_argument('--timeout', type=int, default=120)
  ap.add_argument('--per-design', help='writes "<design> <kind> <n>" lines')
  ap.add_argument('paths', nargs='+')
  args = ap.parse_args()
  todo = designs(args.paths)
  kinds = []
  total = {}
  hit = {}
  failed = []
  rows = []
  with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
    futs = [ex.submit(run, os.path.abspath(args.surelog),
                      os.path.abspath(args.work), n, os.path.abspath(f),
                      args.timeout) for n, f in todo]
    for fu in concurrent.futures.as_completed(futs):
      name, counts = fu.result()
      if counts is None:
        failed.append(name)
        continue
      for k, n in counts.items():
        if k not in kinds:
          kinds.append(k)
        total[k] = total.get(k, 0) + n
        if n:
          hit[k] = hit.get(k, 0) + 1
          rows.append((name, k, n))
  print(f'designs: {len(todo)}, not checked: {len(failed)}')
  print('| kind | mismatches | designs |')
  print('|---|---:|---:|')
  for k in kinds:
    print(f'| {k} | {total.get(k, 0)} | {hit.get(k, 0)} |')
  if args.per_design:
    with open(args.per_design, 'w') as f:
      for name, k, n in sorted(rows):
        f.write(f'{name}|{k}|{n}\n')
  return 0


if __name__ == '__main__':
  sys.exit(main())
