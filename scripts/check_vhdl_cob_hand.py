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

With --prove, each case is instead proven on a synthesis reader's netlist:
Surelog (`-elabuhdm -synth`, the batch.txt line's files and -vhdlcond), then
uhdm2rtlil's read_uhdm, `proc; flatten; opt`, and `sat -prove` of every
check_<n> port (`clk2fflogic; sat -seq` when flops remain).  A check is
proven for the inputs inside their declared ranges: each `in` port of a VHDL
top whose subtype is an integer range (natural, `integer range a to b`, a
named subtype) or an enumeration that does not fill its bits is held in
range through a wrapper, ok_<n> = !in_range or check_<n>.  The failing checks
are compared with the `EXPECTED TO FAIL` header of the case: the checks it
names (`check_2`, `check_1 to check_3`, or every check when it names none).
A proof is vacuous when the netlist has a combinational loop (yosys `check`
reports a logic loop): sat can then prove anything, so such a case is
reported as not proven ("vacuous: ...").  --suite proves the cases of other
*Cob suites under third_party/tests (same batch.txt format as Vhdl2019Cob)
instead of the hand-written ones.

  scripts/check_vhdl_cob_hand.py [--nvc nvc] [name ...]
  scripts/check_vhdl_cob_hand.py --prove --yosys Y --plugin P [--surelog S]
                                 [--suite S ...] [-j N] [name ...]
"""

import argparse
import concurrent.futures
import json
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


# --prove: the read_uhdm proof.

INT_HIGH = 2**31 - 1


def run(cmd, cwd, timeout=900):
  try:
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True,
                       errors='replace', timeout=timeout)
  except subprocess.TimeoutExpired:
    return 124, 'timeout'
  return r.returncode, r.stdout + r.stderr


def proof_cases(suites=None):
  """(name, cwd, surelog args, top, file holding the header) of every case of
  the hand-written suites, or of the named *Cob suites under
  third_party/tests."""
  roots = ([(s, os.path.join(ROOT, 'third_party', 'tests', s)) for s in suites]
           if suites else [('Vhdl2019Cob', VHDL2019), ('MixedLangCob', MIXED)])
  for suite, root in roots:
    for line in open(os.path.join(root, 'batch.txt')):
      args = shlex.split(line)
      if not args:
        continue
      cwd = os.path.join(root, args[args.index('-cd') + 1])
      extra, files = [], []
      for i, a in enumerate(args):
        if a == '-vhdlcond':
          extra += [a, args[i + 1]]
        elif a.startswith('--work=') or (
            re.search(r'\.(vhdl?|sv|v)$', a, re.I) and args[i - 1] != '-l'):
          files.append(a)
      if suite != 'MixedLangCob':
        top = os.path.basename(files[-1]).split('.cob.')[0]
        header = os.path.join(cwd, files[-1])
      else:
        top = os.path.basename(cwd)
        header = next((os.path.join(cwd, f) for f in files
                       if not f.startswith('-') and 'EXPECTED TO FAIL' in open(os.path.join(cwd, f),
                                                     errors='replace').read()),
                      None)
      # A suite named with --suite is named by file: its tops repeat.
      name = (os.path.relpath(os.path.join(cwd, files[-1]), root)
              if suites else top)
      yield f'{suite}/{name}', cwd, extra + files, top, header


def expected_fails(header):
  """The checks the EXPECTED TO FAIL header names; None when there is none,
  'all' when it names no check."""
  if header is None:
    return None
  text = open(header, errors='replace').read()
  m = re.search(r'EXPECTED TO FAIL(.*?)\n(?!\s*(--|//))', text, re.S)
  if not m:
    return None
  body = m.group(1)
  names = set()
  for a, b in re.findall(r'check_(\d+) to check_(\d+)', body):
    names.update(f'check_{k}' for k in range(int(a), int(b) + 1))
  names.update('check_' + k for k in re.findall(r'check_(\d+)', body))
  return names or 'all'


def vhdl_text(cwd, files):
  return '\n'.join(re.sub(r'--[^\n]*', '', open(os.path.join(cwd, f),
                                               errors='replace').read())
                   for f in files if re.search(r'\.vhdl?$', f, re.I)).lower()


def split_top(s, sep):
  out, depth, cur = [], 0, ''
  for ch in s:
    depth += {'(': 1, ')': -1}.get(ch, 0)
    if ch == sep and depth == 0:
      out.append(cur)
      cur = ''
    else:
      cur += ch
  return out + [cur]


def in_ranges(src, top):
  """{in port: (low, high) or ('enum', count)} of the VHDL entity `top`."""
  m = re.search(r'\bentity\s+' + top + r'\s+is\b', src)
  if not m:
    return {}
  rest = src[m.end():]
  mp, me = re.search(r'\bport\s*\(', rest), re.search(r'\bend\b', rest)
  if not mp or (me and me.start() < mp.start()):
    return {}
  i = j = m.end() + mp.end()
  depth = 1
  while depth:
    depth += {'(': 1, ')': -1}.get(src[j], 0)
    j += 1
  consts = {}
  for c in re.finditer(r'\b(\w+)\s*:\s*(?:integer|natural|positive)[^:;]*'
                       r':=\s*([^;)]+)', src):
    consts.setdefault(c.group(1), c.group(2))
  types = {t.group(1): t.group(2).strip()
           for t in re.finditer(r'\b(?:sub)?type\s+(\w+)\s+is\s+([^;]+);', src)}

  def value(e, depth=0):
    e = re.sub(r"\b(integer|natural|positive)'high\b", str(INT_HIGH), e)
    e = re.sub(r"\binteger'low\b", str(-INT_HIGH - 1), e)

    def name(n):
      w = n.group(0)
      if w in ('mod', 'rem', 'abs'):
        return {'mod': '%', 'rem': '%'}.get(w, w)
      if w in consts and depth < 10:
        return f'({value(consts[w], depth + 1)})'
      raise ValueError(w)
    return int(eval(re.sub(r'[a-z_]\w*', name, e).replace('/', '//'),
                    {'__builtins__': {'abs': abs}}))

  def bounds(t, depth=0):
    t = t.strip()
    r = re.match(r'^(\w+)?\s*range\s+(.+?)\s+(to|downto)\s+(.+)$', t)
    if r:
      a, b = value(r.group(2)), value(r.group(4))
      return (a, b) if r.group(3) == 'to' else (b, a)
    if t in ('natural', 'positive'):
      return (int(t == 'positive'), INT_HIGH)
    if t in types and depth < 10:
      d = types[t]
      if d.startswith('('):
        return ('enum', len(split_top(d[1:d.rindex(')')], ',')))
      return bounds(d, depth + 1)
    return None

  out = {}
  for decl in split_top(src[i:j - 1], ';'):
    if ':' not in decl:
      continue
    names, sub = decl.split(':', 1)
    mode = re.match(r'^\s*(in|out|inout|buffer)?\s*(.*)$',
                    sub.split(':=')[0], re.S)
    if (mode.group(1) or 'in') != 'in':
      continue
    try:
      b = bounds(' '.join(mode.group(2).split()))
    except (ValueError, SyntaxError):
      b = None
    if b:
      out.update({n.strip(): b for n in names.split(',')})
  return out


def logic_loop(yosys, plugin, read, work):
  """The combinational loop yosys `check` finds in the netlist `read`
  builds, or None.  A sat proof through such a loop is vacuous."""
  rc, out = run([yosys, '-m', plugin, '-p', read + 'check'], work)
  m = re.search(r'found logic loop in module (\S+)', out)
  if m:
    return m.group(1).rstrip(':')
  if rc:
    m = re.findall(r'^ERROR: (.*)$', out, re.M)
    raise RuntimeError(m[0] if m else f'exit {rc}')
  return None


def prove(case, surelog, yosys, plugin, scratch):
  """(name, failing checks or an error string, expected fails)."""
  name, cwd, args, top, header = case
  work = os.path.join(scratch, name.replace('/', '_'))
  os.makedirs(work)
  expected = expected_fails(header)
  rc, out = run([surelog, '-parse', '-nocache', '-nobuiltin', '-elabuhdm',
                 '-synth', '-o', work] + args, cwd)
  uhdm = os.path.join(work, 'slpp_all', 'surelog.uhdm')
  errors = re.findall(r'^\[(?:ERR|FTL|SNT):.*$', out, re.M)
  if errors or not os.path.isfile(uhdm):
    return name, 'Surelog: ' + (errors[0] if errors else 'no UHDM'), expected
  def reader(hier):
    return (f'read_uhdm {uhdm}; {hier}; proc; flatten; '
            'delete t:$check t:$print t:$assert; opt; ')
  read = reader(f'hierarchy -top {top}')
  rc, out = run([yosys, '-m', plugin, '-p', read + 'write_json top.json'],
                work)
  if rc and f"Module `{top}' not found" in out:
    # The design's top is another unit than the file's name.
    read = reader('hierarchy -auto-top')
    rc, out = run([yosys, '-m', plugin, '-p', read + 'write_json top.json'],
                  work)
  if rc:
    m = re.findall(r'^ERROR: (.*)$', out, re.M)
    return name, 'read_uhdm: ' + (m[0] if m else f'exit {rc}'), expected
  modules = json.load(open(os.path.join(work, 'top.json')))['modules']
  if top not in modules:
    top = next((m for m, d in modules.items()
                if d.get('attributes', {}).get('top')), None)
    if top is None:
      return name, 'read_uhdm: no top module', expected
  ports = modules[top]['ports']
  checks = sorted((p for p in ports if p.startswith('check_')),
                  key=lambda p: int(p[6:]) if p[6:].isdigit() else 0)
  if not checks:
    return name, 'no check port', expected
  conds = []
  for p, b in in_ranges(vhdl_text(cwd, args),
                        top).items():
    if p not in ports or ports[p]['direction'] != 'input':
      continue
    width = len(ports[p]['bits'])
    if b[0] == 'enum':
      if 2**width > b[1]:
        conds.append(f"(\\{p}  < {width}'d{b[1]})")
    elif b[0] < 0:
      conds.append(f'($signed(\\{p} ) >= {b[0]} && $signed(\\{p} ) <= {b[1]})')
    else:
      conds.append(f'(\\{p}  >= {b[0]} && \\{p}  <= {b[1]})')
  if conds:
    decls, conns = [], []
    for p, d in ports.items():
      width = len(d['bits'])
      vec = f'[{width - 1}:0] ' if width > 1 else ''
      if d['direction'] == 'input':
        decls.append(f'input {vec}\\{p} ')
        conns.append(f'.\\{p} (\\{p} )')
      else:
        decls.append(f'output {vec}\\cob_o_{p} ')
        conns.append(f'.\\{p} (\\cob_o_{p} )')
    decls += [f'output \\ok_{c} ' for c in checks]
    with open(os.path.join(work, 'ok_wrap.v'), 'w') as f:
      f.write('module cob_ok_wrap(' + ',\n  '.join(decls) + ');\n')
      f.write(f'  \\{top}  cob_dut (' + ', '.join(conns) + ');\n')
      f.write('  wire cob_in_range = ' + ' && '.join(conds) + ';\n')
      for c in checks:
        f.write(f'  assign \\ok_{c}  = !cob_in_range || \\cob_o_{c} ;\n')
      f.write('endmodule\n')
    read = (f'read_uhdm {uhdm}; read_verilog -sv ok_wrap.v; '
            'hierarchy -top cob_ok_wrap; proc; flatten; '
            'delete t:$check t:$print t:$assert; opt; ')
    outs = {c: 'ok_' + c for c in checks}
  else:
    outs = {c: c for c in checks}
  rc, out = run([yosys, '-m', plugin, '-p',
                 read + 'select -assert-none t:*dff* t:*dlatch* t:$mem*'],
                work)
  sat = ('sat -verify' if rc == 0 else
         'clk2fflogic; sat -verify -seq 20 -set-init-zero -prove-skip 1')

  def proven(names):
    rc, out = run([yosys, '-m', plugin, '-p', read + sat + ' ' +
                   ' '.join(f'-prove {outs[c]} 1' for c in names)], work)
    if rc and 'proof did fail' not in out:
      m = re.findall(r'^ERROR: (.*)$', out, re.M)
      raise RuntimeError(m[0] if m else f'exit {rc}')
    return rc == 0

  try:
    loop = logic_loop(yosys, plugin, read, work)
    if loop:
      return name, f'vacuous: combinational loop in {loop}', expected
    if proven(checks):
      return name, set(), expected
    return name, {c for c in checks if not proven([c])}, expected
  except RuntimeError as e:
    return name, f'yosys: {e}', expected


def check_key(c):
  """Sort key of a check port: check_<n> by n, other names after them."""
  return (0, int(c[6:]), '') if c[6:].isdigit() else (1, 0, c)


def prove_all(args):
  scratch = tempfile.mkdtemp()
  failed = 0
  try:
    todo = [c for c in proof_cases(args.suite)
            if not args.names or any(n in c[0] for n in args.names)]
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
      for name, fails, expected in pool.map(
          lambda c: prove(c, args.surelog, args.yosys, args.plugin, scratch),
          todo):
        if isinstance(fails, str):
          status = ('expected to fail: ' if expected else 'ERROR: ') + fails
          failed += expected is None
        elif not fails:
          status = 'proven' + (', but its header says EXPECTED TO FAIL'
                               if expected else '')
          failed += expected is not None
        else:
          names = ' '.join(sorted(fails, key=check_key))
          if expected is None:
            status = 'FAILS: ' + names
            failed += 1
          elif expected == 'all' or expected == fails:
            status = 'fails as expected: ' + names
          else:
            status = (f'fails {names}; its header names '
                      + ' '.join(sorted(expected, key=check_key)))
            failed += 1
        print(f'{name}: {status}', flush=True)
  finally:
    shutil.rmtree(scratch, ignore_errors=True)
  return failed


def main():
  ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
  ap.add_argument('names', nargs='*', help='substrings of the cases to run')
  ap.add_argument('--nvc', default=shutil.which('nvc'))
  ap.add_argument('--prove', action='store_true',
                  help='prove the checks on read_uhdm instead')
  ap.add_argument('--surelog',
                  default=os.path.join(ROOT, 'build', 'bin', 'surelog'))
  ap.add_argument('--yosys', default=shutil.which('yosys'))
  ap.add_argument('--plugin', help="uhdm2rtlil's uhdm2rtlil.so")
  ap.add_argument('--suite', action='append',
                  help='with --prove: a *Cob suite under third_party/tests '
                  'to prove instead of the hand-written ones (repeatable)')
  ap.add_argument('-j', '--jobs', type=int, default=4)
  args = ap.parse_args()
  if args.prove:
    if not args.yosys or not args.plugin:
      sys.exit('--prove needs --yosys and --plugin')
    sys.exit(1 if prove_all(args) else 0)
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
