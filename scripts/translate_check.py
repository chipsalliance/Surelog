#!/usr/bin/env python3
"""Checks Surelog's -vhd2sv translation of designs.

For each case (a set of VHDL / SystemVerilog sources and a top unit):

  translate  surelog -vhd2sv -o <work>/<case>/sv; a named refusal (UH0771)
             is reported as such, not as a failure.
  reparse    the translated file list compiles in Surelog (-elabuhdm) with
             no error.
  lint       verilator --lint-only accepts it.
  formal     yosys + uhdm2rtlil read the original design and the
             translation; a miter of the two tops is proven (sat
             -prove-asserts, -seq N for a clocked one, from a zero state).
  cosim      the original under nvc (a VHDL top; for a MixedLangCob case its
             golden.vhd) and the translation under Verilator run the same
             random vectors; their outputs are compared cycle by cycle.  The
             toggle coverage of the vectors over the input bits is recorded:
             a cosim passes only when every input bit takes both values.

Usage:
  translate_check.py --surelog <bin> --work <dir> vhdl <top> <files...>
  translate_check.py --surelog <bin> --work <dir> mixed <MixedLangCob dir>
  translate_check.py --surelog <bin> --work <dir> suite <cases.txt>
      (one case per line: "vhdl <top> <files...>" or "mixed <dir>",
      relative to the file's directory; a "vhdl" line may name library
      maps, "-map <file>", as --map does)
  --map <file> (repeatable): a library map, `library <name> <files>;`,
      given to Surelog; nvc analyzes those files into that library.

Tools: --yosys (env UHDM2RTLIL_YOSYS, default `yosys` on the PATH),
--plugin (env UHDM2RTLIL_PLUGIN, default `uhdm2rtlil`, which yosys looks up
in its plugin directory), --verilator (env VERILATOR) and --nvc (env NVC).
Prints one line per case and a summary table.
"""

import argparse
import collections
import json
import os
import random
import re
import shlex
import shutil
import subprocess
import sys

# The tools: an option, else an environment variable, else the PATH.
YOSYS = os.environ.get("UHDM2RTLIL_YOSYS", "yosys")
PLUGIN = os.environ.get("UHDM2RTLIL_PLUGIN", "uhdm2rtlil")
VERILATOR = os.environ.get("VERILATOR", "verilator")
NVC = os.environ.get("NVC", "nvc")
# --xz: the X/Z formal check of every proven SystemVerilog case, not only of
# those whose translation writes X or Z literals.
FORCE_XZ = False
CYCLES = 96
SEQ = 12


def run(cmd, cwd=None, timeout=600):
    try:
        p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=timeout,
                           text=True, errors="replace")
        return p.returncode, p.stdout
    except subprocess.TimeoutExpired:
        return 124, "timeout"


def surelog_errors(log):
    m = re.search(r"\[  ERROR\] : (\d+)", log)
    f = re.search(r"\[  FATAL\] : (\d+)", log)
    s = re.search(r"\[ SYNTAX\] : (\d+)", log)
    n = sum(int(x.group(1)) for x in (m, f, s) if x)
    return n


# ------------------------------------------------------------------- tops
class Top:
    """A top as its files declare it: `name` as spelled there (a VHDL
    extended identifier `\\x\\`, an SV escaped identifier `\\x`), and
    its spelling for each tool."""

    def __init__(self, name, vhdl):
        self.name, self.vhdl = name, vhdl

    @property
    def sl(self):
        """For Surelog's -top and Verilator's --top-module: an escaped SV
        name without its backslash."""
        if not self.vhdl and self.name.startswith("\\"):
            return self.name[1:]
        return self.name

    @property
    def ys(self):
        """For yosys' hierarchy -top: a basic VHDL name in lower case, as
        read_uhdm names the module."""
        if self.vhdl and not self.name.startswith("\\"):
            return self.name.lower()
        return self.name


def _canon(n):
    """A name as compared across languages: without its backslashes, a
    basic identifier in lower case."""
    n = n.strip()
    if n.startswith("\\"):
        return n[1:].rstrip("\\").replace("\\\\", "\\")
    return n.lower()


def case_dir(name):
    """The work directory of a case: a top's backslash (`\\1dff`) would
    break the make of Verilator's build in it."""
    return name.replace("\\", "_")


def find_top(files, top):
    """The declaration of top in files (the original's or the
    translation's, which may spell it otherwise: `entity TESTCASE` read
    back as `work@testcase`, `module \\1dff` as `entity \\1dff\\`)."""
    found = None
    for path in files:
        vhdl = path.lower().endswith((".vhd", ".vhdl"))
        try:
            text = open(path, errors="replace").read()
        except OSError:
            continue
        text = re.sub(r"--[^\n]*" if vhdl else r"//[^\n]*", "", text)
        pat = (r"\bentity\s+(\\(?:[^\\\n]|\\\\)+\\|[A-Za-z]\w*)\s+is\b"
               if vhdl else r"\bmodule\s+(\\\S+|[A-Za-z_]\w*)")
        for m in re.finditer(pat, text, re.I if vhdl else 0):
            if m.group(1) == top:
                return Top(m.group(1), vhdl)
            if found is None and _canon(m.group(1)) == _canon(top):
                found = Top(m.group(1), vhdl)
    if found:
        return found
    vhdl = top.endswith("\\") or not top.startswith("\\") and any(
        f.lower().endswith((".vhd", ".vhdl")) for f in files)
    return Top(top, vhdl)


# ------------------------------------------------------------------ ports
def yosys_ports(uhdm, top, log_path):
    """The top's ports from yosys + uhdm2rtlil: [(name, dir, width)]."""
    js = log_path + ".json"
    script = (f"read_uhdm {uhdm}; hierarchy -top {top}; proc; "
              f"write_json {js}")
    rc, out = run([YOSYS, "-q", "-m", PLUGIN, "-p", script], timeout=900)
    with open(log_path, "w") as f:
        f.write(out)
    if rc != 0 or not os.path.exists(js):
        return None
    with open(js) as f:
        j = json.load(f)
    mods = j["modules"]
    m = mods.get(top) or next(
        (v for k, v in mods.items() if k.lower() == top.lower()), None)
    if m is None and len(mods) == 1:
        m = next(iter(mods.values()))
    if m is None:
        return None
    ports = []
    for name, p in m["ports"].items():
        ports.append((name, p["direction"], len(p["bits"])))
    return ports


def is_clock(name):
    return name.lower() in ("clk", "clock", "ck", "i_clk", "clk_i")


# ---------------------------------------------------------------- formal
def int_range(ty):
    """(lo, hi) of an integer port type, or None."""
    if ty is None:
        return None
    t = ty.lower().replace(" ", "")
    m = re.match(r"^(integer|natural|positive)(range(.+?)(to|downto)"
                 r"(.+))?$", t)
    if not m:
        return None
    if m.group(2):
        a, b = static_int(m.group(3)), static_int(m.group(5))
        if a is None or b is None:
            return None
        return (min(a, b), max(a, b))
    return {"integer": (-2**31, 2**31 - 1), "natural": (0, 2**31 - 1),
            "positive": (1, 2**31 - 1)}[m.group(1)]


def static_int(e):
    """The value of an integer expression of literals (generics already
    substituted), or None."""
    if not re.fullmatch(r"[0-9+\-*/() ]+", e):
        return None
    try:
        v = eval(e.replace("/", "//"), {"__builtins__": {}})
    except Exception:
        return None
    return v if isinstance(v, int) else None


def generic_defaults(head):
    """name -> default of the integer generics of an entity header."""
    gm = re.search(r"\bgeneric\s*\(", head, re.I)
    if not gm:
        return {}
    pm = re.search(r"\bport\s*\(", head, re.I)
    body = head[gm.end():pm.start() if pm else len(head)]
    vals = {}
    for d in body.split(";"):
        m = re.match(r"\s*([\w\s,]+?)\s*:\s*(integer|natural|positive)"
                     r"[^:]*:=\s*(.+?)\s*\)?\s*$", d, re.I | re.S)
        if not m:
            continue
        expr = m.group(3)
        for k, v in vals.items():
            expr = re.sub(r"\b" + k + r"\b", f"({v})", expr, flags=re.I)
        v = static_int(expr)
        if v is None:
            continue
        for n in m.group(1).split(","):
            vals[n.strip().lower()] = v
    return vals


SV_KEYWORDS = set("""
accept_on alias always always_comb always_ff always_latch and assert assign
assume automatic before begin bind bins binsof bit break buf bufif0 bufif1
byte case casex casez cell chandle checker class clocking cmos config const
constraint context continue cover covergroup coverpoint cross deassign default
defparam design disable dist do edge else end endcase endchecker endclass
endclocking endconfig endfunction endgenerate endgroup endinterface endmodule
endpackage endprimitive endprogram endproperty endspecify endsequence endtable
endtask enum event eventually expect export extends extern final first_match
for force foreach forever fork forkjoin function generate genvar global
highz0 highz1 if iff ifnone ignore_bins illegal_bins implements implies import
incdir include initial inout input inside instance int integer interconnect
interface intersect join join_any join_none large let liblist library local
localparam logic longint macromodule matches medium modport module nand
negedge nettype new nexttime nmos nor noshowcancelled not notif0 notif1 null
or output package packed parameter pmos posedge primitive priority program
property protected pull0 pull1 pulldown pullup pulsestyle_ondetect
pulsestyle_onevent pure rand randc randcase randsequence rcmos real realtime
ref reg reject_on release repeat restrict return rnmos rpmos rtran rtranif0
rtranif1 s_always s_eventually s_nexttime s_until s_until_with scalared
sequence shortint shortreal showcancelled signed small soft solve specify
specparam static string strong strong0 strong1 struct super supply0 supply1
sync_accept_on sync_reject_on table tagged task this throughout time
timeprecision timeunit tran tranif0 tranif1 tri tri0 tri1 triand trior
trireg type typedef union unique unique0 unsigned until until_with untyped
use uwire var vectored virtual void wait wait_order wand weak weak0 weak1
while wildcard wire with within wor xnor xor""".split())


def sv_ident(n):
    """A port name as written in an instance connection: escaped (with the
    blank that ends it) unless it is a simple identifier that is not a
    keyword (`reset*`, `q~`, `module`)."""
    if n.startswith("\\"):
        return n if n.endswith(" ") else n + " "
    if n in SV_KEYWORDS or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_$]*", n):
        return "\\" + n + " "
    return n


def _const(v, w):
    return f"{w}'" + format(v & ((1 << w) - 1), f"0{w}b")


def pkey(n):
    """A port name as both sides spell it: VHDL is case-insensitive, and an
    extended identifier (\\in\\, a keyword in VHDL) is read with its
    backslashes."""
    return n.lower().replace("\\", "")


def tcn(n):
    """The SystemVerilog testbench's name for a port: "tcp_" + its name,
    apart from the testbench's own names (tc_fd, tc_k, ...)."""
    return "tcp_" + re.sub(r"\W", "_", n)


def gold_wrapper(ports, sv_ports, rtypes, path):
    """An RTLIL module gold_w around gold with the translation's port
    widths (VHDL-2019 integer ports have 64 bits in the model, the
    translation's int 32) and an $assume of the range of each integer
    input: outside it the VHDL design is in error.  None when not needed."""
    svw = {pkey(n): w for (n, d, w) in sv_ports}
    # The wrapper's ports take the translation's spelling (VHDL names are
    # case-insensitive, the model lowercases them).
    svn = {pkey(n): n for (n, d, w) in sv_ports}
    lines, cells, need = ["module \\gold_w"], [], False
    conns = []
    k = 0
    for i, (n, d, w) in enumerate(ports):
        gw = svw.get(pkey(n), w)
        wn = svn.get(pkey(n), n)
        if wn != n:
            need = True
        orng = int_range(rtypes.get(n.lower()))
        rng = orng if d == "input" else None
        lines.append(f"  wire width {gw} {d} {i + 1} \\{wn}")
        if gw == w:
            conns.append(f"    connect \\{n} \\{wn}")
        else:
            need = True
            if d == "input":
                if gw < w:
                    ext = " ".join([f"\\{wn} [{gw - 1}]"] * (w - gw))
                    conns.append(f"    connect \\{n} {{ {ext} \\{wn} }}")
                else:
                    conns.append(f"    connect \\{n} \\{wn} [{w - 1}:0]")
            else:
                lines.append(f"  wire width {w} \\tc_{n}")
                conns.append(f"    connect \\{n} \\tc_{n}")
                if gw <= w:
                    cells.append(f"  connect \\{wn} \\tc_{n} [{gw - 1}:0]")
                else:
                    # Sign or zero extension, by the range of the integer.
                    msb = f"\\tc_{n} [{w - 1}]" \
                        if orng is None or orng[0] < 0 else "1'0"
                    ext = " ".join([msb] * (gw - w))
                    cells.append(f"  connect \\{wn} {{ {ext} \\tc_{n} }}")
        if rng is None:
            continue
        lo, hi = rng
        sgn = 1 if lo < 0 else 0
        if not sgn and lo == 0 and hi >= (1 << gw) - 1:
            continue
        if sgn and lo <= -(1 << (gw - 1)) and hi >= (1 << (gw - 1)) - 1:
            continue
        need = True
        for op, bound in (("$ge", lo), ("$le", hi)):
            k += 1
            lines.append(f"  wire \\tc_c{k}")
            cells += [f"  cell {op} $tc_c{k}",
                      f"    parameter \\A_SIGNED {sgn}",
                      f"    parameter \\B_SIGNED {sgn}",
                      f"    parameter \\A_WIDTH {gw}",
                      f"    parameter \\B_WIDTH 64",
                      f"    parameter \\Y_WIDTH 1",
                      f"    connect \\A \\{wn}",
                      f"    connect \\B {_const(bound, 64)}",
                      f"    connect \\Y \\tc_c{k}",
                      "  end",
                      f"  cell $assume $tc_a{k}",
                      f"    connect \\A \\tc_c{k}",
                      "    connect \\EN 1'1",
                      "  end"]
    if not need:
        return None
    text = "\n".join(lines + ["  cell \\gold \\u"] + conns + ["  end"] +
                     cells + ["end"]) + "\n"
    with open(path, "w") as f:
        f.write(text)
    return path


# An $aldff whose async-load value is its own Q (a VHDL process with an
# asynchronous reset that some signal of it does not reset: `res(7 downto
# 0)` holds while nReset is low) is a hold, an enable of the clock.  But
# async2sync drives Q from ALOAD ? AD : q, and AD reads Q: a loop that
# leaves those bits free, so even orig against orig fails.  On such a
# FAIL, each side is read into RTLIL first, each slice of such a cell made
# a $dffe enabled when ALOAD is not active, and the miter run again.
def self_loading_aldff(out):
    """Whether yosys' log has an $aldff: hold_aldff changes only those of
    AD == Q."""
    return "$aldff" in out


def hold_aldff(il):
    """In the RTLIL file il, each $aldff slice of AD == Q made a $dffe that
    loads D at the clock when ALOAD is not active.  The count made."""
    text = open(il).read()
    out, n = [], 0
    for blk in re.split(r"(?m)^(?=  cell )", text):
        m = re.match(r"  cell \$aldff (\S+)", blk)
        if not m:
            out.append(blk)
            continue
        body, rest = blk.split("  end\n", 1)
        # write_rtlil may end a line with a comment of the names.
        body = re.sub(r"(?m)[ \t]+#.*$", "", body)
        par = dict(re.findall(r"(?m)^    parameter \\(\w+) (.*)$", body))
        con = dict(re.findall(r"(?m)^    connect \\(\w+) (.*)$", body))
        if con.get("AD") is None or con["AD"] != con.get("Q"):
            out.append(blk)
            continue
        pol = par["ALOAD_POLARITY"]
        en = pol[:-1] + ("0" if pol.endswith("1") else "1")
        out.append(f"  cell $dffe {m.group(1)}\n"
                   f"    parameter \\CLK_POLARITY {par['CLK_POLARITY']}\n"
                   f"    parameter \\EN_POLARITY {en}\n"
                   f"    parameter \\WIDTH {par['WIDTH']}\n"
                   f"    connect \\CLK {con['CLK']}\n"
                   f"    connect \\D {con['D']}\n"
                   f"    connect \\EN {con['ALOAD']}\n"
                   f"    connect \\Q {con['Q']}\n"
                   "  end\n" + rest)
        n += 1
    with open(il, "w") as f:
        f.write("".join(out))
    return n


def held_side(read, top, il):
    """A side's read, its self-loading $aldff slices held: the lines that
    read it back, or None."""
    sp = il + ".ys"
    with open(sp, "w") as f:
        f.write("\n".join([read, f"hierarchy -top {top} ",
                           "proc; flatten; memory; splitcells",
                           f"write_rtlil {il}"]) + "\n")
    rc, _ = run([YOSYS, "-m", PLUGIN, "-s", sp], timeout=900)
    if rc != 0 or not os.path.isfile(il) or hold_aldff(il) == 0:
        return None
    return [f"read_rtlil {il}", f"hierarchy -top {top} ",
            "async2sync; opt_clean"]


# The space after a top: a VHDL extended identifier ends with a backslash,
# which a yosys script reads as the continuation of the line.
def formal(orig_uhdm, trans_uhdm, top, clocked, log_path, wrapper=None,
           gate_wrapper=None, noinit=False, xz=False, gate_top=None):
    """The miter of orig (gold) and trans (gate).  With gate_wrapper (a
    control: orig against a second read of orig), the gate is wrapped as
    the gold is.  With noinit, both start from zero, their initial values
    dropped: read_uhdm keeps a VHDL signal's initial value but not an SV
    initial process, so the values at time 0 are cosim's to check.  With xz,
    the X and Z bits are compared too: sat reads a z constant as 0, so the
    z bits of both designs are made x, and a gold x is no longer ignored.
    It checks where the metavalues are, which neither the default miter
    (-ignore_gold_x) nor cosim (two-state Verilator) sees.  gate_top is the
    gate's top, when spelled otherwise."""
    gate_top = gate_top or top
    # The designs' own assertions are not proved: they hold for some inputs
    # only.  Whether both fire the same is cosim's to check.
    drop = ["chformal -remove"] + (["setattr -unset init w:*"] if noinit
                                   else [])
    seq = f"-seq {SEQ} -set-init-zero" if clocked else ""
    wrap = [f"read_rtlil {wrapper}", "hierarchy -top gold_w", "flatten",
            "delete gold", "rename gold_w gold"] if wrapper else []
    gwrap = [f"read_rtlil {gate_wrapper}", "hierarchy -top gate_w",
             "flatten", "delete gate", "rename gate_w gate"] \
        if gate_wrapper else []
    # The gate read by yosys' own Verilog front end, from the file list.
    if trans_uhdm.endswith(".f"):
        files = [os.path.join(os.path.dirname(trans_uhdm), l.strip())
                 for l in open(trans_uhdm) if l.strip()]
        read_gate = "read_verilog -sv -defer " + " ".join(files)
    else:
        read_gate = f"read_uhdm {trans_uhdm}"
    read_gold = f"read_uhdm {orig_uhdm}"
    gold = [read_gold, f"hierarchy -top {top} ",
            "proc; flatten; memory; async2sync; opt_clean"]
    gate = [read_gate, f"hierarchy -top {gate_top} ",
            "proc; flatten; memory; async2sync; opt_clean"]
    run_miter = formal_xz if xz else formal_miter
    res, out = run_miter(gold, gate, seq, drop, wrap, gwrap, log_path)
    if res == "FAIL" and self_loading_aldff(out):
        hg = held_side(read_gold, top, log_path + ".gold_held.il")
        ht = held_side(read_gate, gate_top, log_path + ".gate_held.il")
        if hg or ht:
            res, _ = run_miter(hg or gold, ht or gate, seq, drop, wrap, gwrap,
                               log_path)
    return res


def formal_miter(gold, gate, seq, drop, wrap, gwrap, log_path):
    """The two-valued miter of the sides gold and gate (their yosys lines):
    the result and the log."""
    script = "\n".join(gold + drop + [
        "rename -top gold"] + wrap + [
        "design -stash gold"] + gate + drop + [
        "rename -top gate"] + gwrap + [
        "design -stash gate",
        "design -copy-from gold -as gold gold",
        "design -copy-from gate -as gate gate",
        "miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter",
        "hierarchy -top miter",
        f"sat -verify -prove-asserts -set-assumes -set-def-inputs {seq} "
        "-enable_undef "
        "-show-ports miter",
    ])
    sp = log_path + ".ys"
    with open(sp, "w") as f:
        f.write(script + "\n")
    rc, out = run([YOSYS, "-m", PLUGIN, "-s", sp], timeout=900)
    with open(log_path, "w") as f:
        f.write(out)
    if rc == 124 and out == "timeout":
        return "timeout", out
    if rc == 0 and "SUCCESS!" in out:
        return "proven", out
    if "FAIL!" in out or "failed" in out.lower():
        return "FAIL", out
    return "error", out


def z_to_x(path):
    """The RTLIL at path with each z bit of its constants made x."""
    with open(path) as f:
        text = f.read()
    text = re.sub(r"(\b\d+')([01xzm-]+)\b",
                  lambda m: m.group(1) + m.group(2).replace("z", "x"), text)
    with open(path, "w") as f:
        f.write(text)


def formal_xz(gold, gate, seq, drop, wrap, gwrap, log_path):
    """formal(..., xz=True): both designs written as RTLIL, their z bits
    made x, then a miter that compares x bits."""
    gil, til = log_path + ".gold.il", log_path + ".gate.il"
    script = "\n".join(gold + drop + [
        "rename -top gold"] + wrap + [
        f"write_rtlil {gil}",
        "design -reset"] + gate + drop + [
        "rename -top gate"] + gwrap + [
        f"write_rtlil {til}",
    ])
    sp = log_path + ".ys"
    with open(sp, "w") as f:
        f.write(script + "\n")
    rc, out = run([YOSYS, "-m", PLUGIN, "-s", sp], timeout=900)
    if rc != 0 or not (os.path.isfile(gil) and os.path.isfile(til)):
        with open(log_path, "w") as f:
            f.write(out)
        return ("timeout" if rc == 124 and out == "timeout" else "error"), out
    z_to_x(gil)
    z_to_x(til)
    script2 = "\n".join([
        f"read_rtlil {gil}",
        f"read_rtlil {til}",
        "miter -equiv -flatten -make_assert gold gate miter",
        "hierarchy -top miter",
        f"sat -verify -prove-asserts -set-assumes -set-def-inputs {seq} "
        "-enable_undef -show-ports miter",
    ])
    sp2 = log_path + ".2.ys"
    with open(sp2, "w") as f:
        f.write(script2 + "\n")
    rc, out2 = run([YOSYS, "-s", sp2], timeout=900)
    with open(log_path, "w") as f:
        f.write(out + "\n" + out2)
    if rc == 124 and out2 == "timeout":
        return "timeout", out
    if rc == 0 and "SUCCESS!" in out2:
        return "proven", out
    if "FAIL!" in out2 or "failed" in out2.lower():
        return "FAIL", out
    return "error", out


# ----------------------------------------------------------------- cosim
def vhdl_port_types(files, top):
    """name -> VHDL subtype indication, from the entity's port clause."""
    for path in files:
        if not path.lower().endswith((".vhd", ".vhdl")):
            continue
        text = open(path, errors="replace").read()
        text = re.sub(r"--[^\n]*", "", text)
        m = re.search(r"\bentity\s+" + re.escape(top) + r"\s+is\b", text,
                      re.I)
        if not m:
            continue
        rest = text[m.end():]
        pm = re.search(r"\bport\s*\(", rest, re.I)
        em = re.search(r"\bend\b", rest, re.I)
        if not pm or (em and em.start() < pm.start()):
            return {}, path, text[:m.start()]
        i = pm.end()
        depth = 1
        j = i
        while j < len(rest) and depth:
            if rest[j] == "(":
                depth += 1
            elif rest[j] == ")":
                depth -= 1
            j += 1
        body = rest[i:j - 1]
        gen = generic_defaults(rest[:pm.start()] + " port (")
        decls, cur, depth = [], "", 0
        for ch in body:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if ch == ";" and depth == 0:
                decls.append(cur)
                cur = ""
            else:
                cur += ch
        decls.append(cur)
        types = {}
        for d in decls:
            if ":" not in d:
                continue
            names, rhs = d.split(":", 1)
            rhs = rhs.split(":=")[0].strip()
            rhs = re.sub(r"^(in|out|inout|buffer)\s+", "", rhs, flags=re.I)
            for n in names.split(","):
                n = n.strip()
                if n:
                    t = rhs.strip()
                    for k, v in gen.items():
                        t = re.sub(r"\b" + k + r"\b", f"({v})", t,
                                   flags=re.I)
                    types[n.lower()] = t
        return types, path, text[:m.start()]
    return None, None, None


def array_types(files):
    """type name -> (left, right, element width) of the one-dimensional
    arrays of std_logic / std_logic_vector the VHDL files declare."""
    subs, arrs = {}, {}
    for path in files:
        if not path.lower().endswith((".vhd", ".vhdl")):
            continue
        text = re.sub(r"--[^\n]*", "", open(path, errors="replace").read())
        for m in re.finditer(r"\bsubtype\s+(\w+)\s+is\s+([^;]+);", text,
                             re.I):
            t = m.group(2).strip().lower()
            v = re.fullmatch(r"std_logic_vector\s*\(\s*(\d+)\s+downto\s+"
                             r"(\d+)\s*\)", t)
            if t == "std_logic":
                subs[m.group(1).lower()] = 1
            elif v:
                subs[m.group(1).lower()] = int(v.group(1)) - int(v.group(2)) + 1
        for m in re.finditer(r"\btype\s+(\w+)\s+is\s+array\s*\(\s*(\d+)\s+"
                             r"(to|downto)\s+(\d+)\s*\)\s+of\s+(\w+)\s*;",
                             text, re.I):
            arrs[m.group(1).lower()] = (int(m.group(2)), int(m.group(4)),
                                        m.group(5).lower())
    return {k: (l, r, subs[e]) for k, (l, r, e) in arrs.items() if e in subs}


def context_clause(prefix):
    """The library / use clauses just before an entity."""
    lines = [l.strip() for l in prefix.split(";")]
    ctx = []
    for l in reversed(lines):
        if re.match(r"^(library|use)\b", l, re.I):
            ctx.insert(0, l + ";")
        elif l:
            break
    return "\n".join(ctx)


def vhdl_conv(ty, width, sig):
    """(to signal from slv v, to slv from signal) for a port type."""
    t = ty.lower().replace(" ", "")
    if t in ("std_logic", "std_ulogic", "bit"):
        return (f"{sig} <= tc_v(0);" if t != "bit" else
                f"{sig} <= to_bit(tc_v(0));",
                f"std_logic_vector'(0 => {sig})" if t != "bit" else
                f"std_logic_vector'(0 => to_stdulogic({sig}))")
    if t == "boolean":
        return (f"{sig} <= tc_v(0) = '1';",
                f"std_logic_vector'(0 => bool2sl({sig}))")
    base = re.match(r"^(std_logic_vector|std_ulogic_vector|unsigned|signed|"
                    r"bit_vector)\b", t)
    if base:
        b = base.group(1)
        if b == "bit_vector":
            return (f"{sig} <= to_bitvector(tc_v({width - 1} downto 0));",
                    f"to_stdlogicvector({sig})")
        return (f"{sig} <= {b}(tc_v({width - 1} downto 0));",
                f"std_logic_vector({sig})")
    rng = int_range(t)
    if rng is not None:
        lo = rng[0]
        if lo < 0:
            return (f"{sig} <= to_integer(signed(tc_v({width - 1} downto 0)));",
                    f"std_logic_vector(to_signed({sig}, {width}))")
        return (f"{sig} <= to_integer(unsigned(tc_v({width - 1} downto 0)));",
                f"std_logic_vector(to_unsigned({sig}, {width}))")
    return None


def sized(ty, w):
    """A vector subtype indication with the port's width as its range."""
    m = re.match(r"^\s*(std_logic_vector|std_ulogic_vector|unsigned|signed|"
                 r"bit_vector)\b", ty, re.I)
    if m:
        return f"{m.group(1)}({w - 1} downto 0)"
    return ty


def make_vectors(inputs, seed, ranges=None):
    """Random input rows; an integer input takes values in its range."""
    rnd = random.Random(seed)
    ranges = ranges or {}
    vecs = []
    for c in range(CYCLES):
        row = []
        for (n, w) in inputs:
            r = ranges.get(n.lower())
            if r:
                v = rnd.randint(r[0], r[1]) & ((1 << w) - 1)
                row.append(format(v, f"0{w}b"))
            else:
                row.append("".join(rnd.choice("01") for _ in range(w)))
        vecs.append(row)
    # Toggle coverage over the input bits.
    total = sum(w for _, w in inputs)
    toggled = 0
    for k, (n, w) in enumerate(inputs):
        for b in range(w):
            vals = {row[k][b] for row in vecs}
            toggled += len(vals) == 2
    return vecs, toggled, total


def cosim(case_dir, ref_files, ref_top, ref_types, ctx, sv_filelist, sv_top,
          ports, sv_ports, libs=None):
    """Runs both; returns (status, detail).  libs: the library of each
    reference file not in work."""
    libs = libs or {}
    ref_types = {pkey(k): v for k, v in ref_types.items()}
    # A VHDL extended identifier, read by yosys without its first backslash.
    ports = [("\\" + n if n.endswith("\\") and not n.startswith("\\")
              else n, d, w) for (n, d, w) in ports]
    sv_names = {pkey(n): n for (n, d, w) in sv_ports}
    sv_w = {pkey(n): w for (n, d, w) in sv_ports}
    # An integer port has 64 bits in the model (VHDL-2019) and 32 in the
    # translation: it is driven and compared at the translation's width,
    # within its range.
    ranges = {}
    def width(n, w):
        r = int_range(ref_types.get(pkey(n)))
        if r is None or pkey(n) not in sv_w:
            return w
        gw = sv_w[pkey(n)]
        lo, hi = r
        if lo < 0:
            lo, hi = max(lo, -(1 << (gw - 1))), min(hi, (1 << (gw - 1)) - 1)
        else:
            hi = min(hi, (1 << gw) - 1)
        ranges[pkey(n)] = (lo, hi)
        return gw
    inputs = [(n, width(n, w)) for (n, d, w) in ports if d == "input" and
              not is_clock(n)]
    clocks = [n for (n, d, w) in ports if d == "input" and is_clock(n)]
    outputs = [(n, width(n, w)) for (n, d, w) in ports if d == "output"]
    # Compare the outputs both tops have, by name and width.
    outputs = [(n, w) for (n, w) in outputs if sv_w.get(pkey(n)) == w]
    sv_inputs = {pkey(n) for (n, d, w) in sv_ports if d == "input"}
    for (n, w) in inputs:
        if pkey(n) not in sv_inputs:
            return "n/a", f"input {n} not in the translation"
    # A design of no output is still run for its assertions.
    asserts = any(re.search(r"^\s*(\w+\s*:\s*)?assert\b", open(f, errors="replace").read(),
                            re.M | re.I) for f in ref_files)
    if not outputs and not asserts:
        return "n/a", "no common output"
    vecs, toggled, total = make_vectors(inputs, 4909, ranges)
    vf = os.path.join(case_dir, "vectors.txt")
    with open(vf, "w") as f:
        for row in vecs:
            f.write(" ".join(row) + "\n")
    cov = f"toggle {toggled}/{total}"
    # ---- VHDL testbench
    atypes = array_types(ref_files)
    decl, drive, show = [], [], []
    # The line buffer holds the widest input.
    tcw = max([256] + [w for _, w in inputs if isinstance(w, int)])
    for (n, w) in inputs + [(c, 1) for c in clocks] + outputs:
        ty = ref_types.get(pkey(n))
        if ty is None:
            return "n/a", f"port {n} type not found"
        ty = sized(ty, w) if ty.strip().lower() not in atypes else ty
        ref_types[pkey(n)] = ty
        decl.append(f"  signal {n} : {ty};")
    # An array port is driven and shown as one vector: the element of
    # index lo + e at bits e * ew + ew - 1 .. e * ew, the same in both test
    # benches.
    arrays = {}
    for (n, w) in inputs + outputs:
        a = atypes.get(ref_types[pkey(n)].strip().lower())
        if a:
            l, r, ew = a
            lo, hi = min(l, r), max(l, r)
            if (hi - lo + 1) * ew != w:
                return "n/a", f"array port {n} of {w} bits"
            arrays[pkey(n)] = (l, r, lo, hi, ew)
    def aconv(n, w):
        l, r, lo, hi, ew = arrays[pkey(n)]
        if ew == 1:
            drv = " ".join(f"{n}({lo + e}) <= tc_v({e});"
                           for e in range(hi - lo + 1))
            els = [f"std_logic_vector'(0 => {n}({i}))"
                   for i in range(hi, lo - 1, -1)]
        else:
            drv = " ".join(f"{n}({lo + e}) <= tc_v({e * ew + ew - 1} downto "
                           f"{e * ew});" for e in range(hi - lo + 1))
            els = [f"std_logic_vector({n}({i}))"
                   for i in range(hi, lo - 1, -1)]
        return (drv, "std_logic_vector'(" + " & ".join(els) + ")")
    for k, (n, w) in enumerate(inputs):
        conv = (aconv(n, w) if pkey(n) in arrays else
                vhdl_conv(ref_types[pkey(n)], w, n))
        if conv is None:
            return "n/a", f"port {n} of type {ref_types[pkey(n)]}"
        drive.append(f"      sread(tc_l, tc_s, tc_n); tc_v := (others => '0');"
                     f" for i in 1 to tc_n loop"
                     f" tc_v(tc_n - i) := to_sl(tc_s(i)); end loop; {conv[0]}")
    for (n, w) in outputs:
        conv = (aconv(n, w) if pkey(n) in arrays else
                vhdl_conv(ref_types[pkey(n)], w, n))
        if conv is None:
            return "n/a", f"port {n} of type {ref_types[pkey(n)]}"
        show.append(f"      write(tc_o, string'(\" \")); "
                    f"write(tc_o, to_string({conv[1]}));")
    assoc = ", ".join(f"{n} => {n}" for (n, w) in
                      inputs + [(c, 1) for c in clocks] + outputs)
    clk_hi = "".join(f"      {c} <= '1';\n" for c in clocks)
    clk_lo = "".join(f"      {c} <= '0';\n" for c in clocks)
    tb = f"""{ctx}
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.textio.all;
entity tc_tb is end;
architecture t of tc_tb is
{chr(10).join(decl)}
  function to_sl(c : character) return std_logic is
  begin
    if c = '1' then return '1'; else return '0'; end if;
  end function;
  function bool2sl(b : boolean) return std_logic is
  begin
    if b then return '1'; else return '0'; end if;
  end function;
begin
  dut : entity work.{ref_top} port map ({assoc});
  process
    file tc_f : std.textio.text open read_mode is "{vf}";
    variable tc_l, tc_o : std.textio.line;
    variable tc_s : string(1 to {tcw});
    variable tc_v : std_logic_vector({tcw - 1} downto 0);
    variable tc_n : natural;
  begin
{clk_lo}    wait for 1 ns;
    while not endfile(tc_f) loop
      readline(tc_f, tc_l);
{chr(10).join(_read_each(drive))}
      wait for 1 ns;
{chr(10).join(show)}
      -- Of std.textio by its selected names: a port of the design named
      -- output (or line, text) would hide them.
      std.textio.writeline(std.textio.output, tc_o);
{clk_hi}      wait for 1 ns;
{clk_lo}      wait for 1 ns;
    end loop;
    wait;
  end process;
end;
"""
    tbv = os.path.join(case_dir, "tc_tb.vhd")
    with open(tbv, "w") as f:
        f.write(tb)
    nvcdir = os.path.join(case_dir, "nvc")
    shutil.rmtree(nvcdir, ignore_errors=True)
    os.makedirs(nvcdir)
    # A file of another library (libs, from -map) is analyzed into it, in
    # its turn: nvc's --work is one per run.
    work_files, pre = [], ""
    for f in ref_files:
        lib = libs.get(os.path.normpath(f))
        if lib is None:
            work_files.append(f)
            continue
        if work_files:
            rc, o = run([NVC, "--std=2019", "-L", nvcdir,
                         f"--work=work:{nvcdir}/work", "-a"] + work_files,
                        cwd=case_dir, timeout=900)
            pre += o
            work_files = []
        rc, o = run([NVC, "--std=2019", "-L", nvcdir,
                     f"--work={lib}:{nvcdir}/{lib}", "-a", f],
                    cwd=case_dir, timeout=900)
        pre += o
    rc, out = run([NVC, "--std=2019", "-L", nvcdir,
                   f"--work=work:{nvcdir}/work", "-a"] +
                  work_files + [tbv, "-e", "tc_tb", "-r"], cwd=case_dir,
                  timeout=900)
    out = pre + out
    with open(os.path.join(case_dir, "nvc.log"), "w") as f:
        f.write(out)
    nvc_out = out
    # An assertion of severity error or failure makes nvc's status 1: the
    # run went on (or stopped where the SystemVerilog one stops, on a
    # failure), which the comparison below sees.
    if rc != 0 and (re.search(r"^\*\* Fatal", out, re.M) or
                    not re.search(r"^\*\* (Error|Failure): ", out, re.M)):
        return "ref-error", "nvc failed on the original (nvc.log)"
    # An index that is a metavalue after time 0: VHDL's to_integer gives 0
    # where SystemVerilog reads X (docs/translate.md).  Verilator, 2-state,
    # may agree by chance: the run neither proves nor disproves the
    # translation.  Of time 0, any delta cycle: the inputs are not set yet
    # (a process sensitive to what it writes runs again before they are).
    late = [l for l in out.splitlines()
            if "TO_INTEGER: metavalue detected" in l and
            not re.match(r"\*\* Warning: 0ms\+\d+:", l)]
    if late:
        return "metaindex", (f"{len(late)} metavalue indices after time 0 "
                             "(nvc.log)")
    ref = [l.split() for l in out.splitlines()
           if re.fullmatch(r"( [01UXZWLH-]+)+", l)]
    # ---- SystemVerilog testbench (its own names: tc_<port>)
    decl, drive, show = [], [], []
    def svdecl(n, w):
        """The port's signal, and for an array its flat vector."""
        if pkey(n) not in arrays:
            return [f"  logic [{w - 1}:0] {tcn(n)};"]
        l, r, lo, hi, ew = arrays[pkey(n)]
        el = "logic" if ew == 1 else f"logic [{ew - 1}:0]"
        return [f"  {el} {tcn(n)} [{l}:{r}];",
                f"  logic [{w - 1}:0] {tcn(n)}_flat;"]
    def flat(n):
        return tcn(n) + "_flat" if pkey(n) in arrays else tcn(n)
    for (n, w) in inputs:
        decl += svdecl(n, w)
    for c in clocks:
        decl.append(f"  logic {tcn(c)};")
    for (n, w) in outputs:
        decl += svdecl(n, w)
    # The arrays from and to their flat vectors.
    unflat, toflat = [], []
    for (n, w) in inputs + outputs:
        if pkey(n) not in arrays:
            continue
        l, r, lo, hi, ew = arrays[pkey(n)]
        if (n, w) in inputs:
            unflat += [f"      {tcn(n)}[{lo + e}] = {tcn(n)}_flat[{e * ew} +: "
                       f"{ew}];" for e in range(hi - lo + 1)]
        else:
            toflat.append(f"  assign {tcn(n)}_flat = {{" + ", ".join(
                f"{tcn(n)}[{i}]" for i in range(hi, lo - 1, -1)) + "};")
    fmt = " ".join("%b" for _ in inputs)
    conns = ", ".join(f".{sv_ident(sv_names[pkey(n)])}({tcn(n)})" for (n, w) in
                      inputs + [(c, 1) for c in clocks] + outputs)
    tbs = f"""module tc_tb;
{chr(10).join(decl)}
{chr(10).join(toflat)}
  {sv_top} dut ({conns});
  integer tc_fd, tc_rc;
  initial begin
{''.join(f'    {tcn(c)} = 0;' + chr(10) for c in clocks)}    #1;
    tc_fd = $fopen("{vf}", "r");
    for (int tc_k = 0; tc_k < {len(vecs)}; tc_k++) begin
      tc_rc = {f'$fscanf(tc_fd, "{fmt}\\n"' + ''.join(', ' + flat(n) for n, w in inputs) + ')' if inputs else '0'};
      if (tc_rc != {len(inputs)}) break;
{chr(10).join(unflat)}
      #1;
      $display(" {' '.join('%b' for _ in outputs)}"{''.join(', ' + flat(n) for n, w in outputs)});
      $display("tc_t %t", $realtime);
{''.join(f'      {tcn(c)} = 1;' + chr(10) for c in clocks)}      #1;
{''.join(f'      {tcn(c)} = 0;' + chr(10) for c in clocks)}      #1;
    end
    $finish;
  end
endmodule
"""
    tbsv = os.path.join(case_dir, "tc_tb.sv")
    with open(tbsv, "w") as f:
        f.write(tbs)
    vdir = os.path.join(case_dir, "vobj")
    shutil.rmtree(vdir, ignore_errors=True)
    rc, out = run([VERILATOR, "--binary", "--timing", "--assert", "-Wno-fatal",
                   "-Wno-lint", "-Wno-style", "--top-module", "tc_tb",
                   "-Mdir", vdir] + sv_files(sv_filelist) + [tbsv],
                  cwd=case_dir,
                  timeout=1800)
    with open(os.path.join(case_dir, "verilator_build.log"), "w") as f:
        f.write(out)
    if rc != 0:
        return "error", "verilator build failed"
    rc, out = run([os.path.join(vdir, "Vtc_tb"), "+verilator+error+limit+1000000"],
                  cwd=case_dir)
    with open(os.path.join(case_dir, "verilator_run.log"), "w") as f:
        f.write(out)
    got = [l.split() for l in out.splitlines()
           if re.fullmatch(r"( [01xz]+)+", l)]
    if outputs and (len(got) != len(ref) or not ref):
        return "FAIL", f"{len(ref)} vs {len(got)} cycles, {cov}"
    compared = skipped = 0
    for c, (a, b) in enumerate(zip(ref, got)):
        for k, (x, y) in enumerate(zip(a, b)):
            if re.search(r"[^01]", x):
                skipped += 1  # a metavalue of VHDL: not compared
                continue
            compared += 1
            if x != y:
                return "FAIL", (f"cycle {c} output {outputs[k][0]}: "
                                f"{x} vs {y}, {cov}")
    # The assertions: in each cycle, the reports of each assertion, of
    # their severity and message.  Before the first inputs, only of a design
    # of no input: an X input reads 0 in two-state Verilator, which does not
    # evaluate an assertion of 4-state values either: those are not
    # compared.  (Verilator evaluates its combinational processes again at
    # $finish, past the last cycle.)
    first = 0 if inputs else -1
    svf = sv_files(sv_filelist)
    ra = {r for r in vhdl_reports(nvc_out, ref_files)
          if first <= r[0] < len(vecs)}
    sa = {r for r in sv_reports(out, svf, dropped_assertions(ref_files))
          if first <= r[0] < len(vecs)}
    skip = four_state(ra | sa | {(0, x, "", "") for x in
                                 translated_asserts(ref_files)}, svf)
    ra = {r for r in ra if r[1] not in skip}
    sa = {r for r in sa if r[1] not in skip}
    # An assertion of a combinational process (a postponed process of the
    # translation) reports when its process runs, on a change of what it
    # reads: Verilator evaluates its combinational processes on any event,
    # so in every cycle the condition fails.  So its reports are compared
    # as runs of cycles: each nvc report is in a run of Verilator's, and
    # each run starts with one.
    comb = comb_asserts(ref_files)
    bad = None
    for key in {r[1:] for r in ra | sa}:
        h = {r[0] for r in ra if r[1:] == key}
        v = {r[0] for r in sa if r[1:] == key}
        if key[0] not in comb:
            diff = h ^ v
        else:
            diff = (h - v) | {c for c in v if c - 1 not in v and c not in h}
        if diff and (bad is None or min(diff) < bad[0]):
            bad = (min(diff), key, min(diff) in h)
    if bad:
        c, key, nvc_side = bad
        return "FAIL", (f"cycle {c} assertion {key[0][0]}:{key[0][1]} "
                        f"({key[1]}{', ' + key[2] if key[2] else ''}) "
                        f"reported by {'nvc' if nvc_side else 'verilator'} "
                        f"only, {cov}")
    notc = "".join(f", assertion not compared (4-state condition): {f}:{l}"
                   for f, l in sorted(skip))
    nrep = len(ra)
    status = "equal" if toggled == total else "equal-partial-toggle"
    return status, (f"{compared} values, {skipped} metavalues skipped, "
                    f"{nrep} assertion reports, {cov}{notc}")


# Both testbenches drive the inputs of cycle k at 1 + 3k time units (1 ns
# in VHDL), and the clocks rise at 2 + 3k: a report at t belongs to cycle
# floor((t - 1) / 3), -1 before the first inputs.  A report is keyed by the
# SystemVerilog line of its assertion: Verilator gives it, and a translated
# assertion ends with a comment of it (`-- dut.sv:12`).
SEVERITY = {"Note": "note", "Info": "note", "Warning": "warning",
            "Error": "error", "Failure": "failure", "Fatal": "failure"}
TIME_FS = {"fs": 1, "ps": 10**3, "ns": 10**6, "us": 10**9, "ms": 10**12,
           "sec": 10**15}
# A condition of 4-state values (===, !==, an x, z or ? digit): two-state
# Verilator does not evaluate it as nvc does.
FOUR_STATE = re.compile(r"===|!==|'[sS]?[bBoOhHdD]?[0-9a-fA-F_]*[xXzZ?]|'[xXzZ]")


def _lines(path, cache):
    if path not in cache:
        try:
            with open(path, errors="replace") as h:
                cache[path] = h.read().splitlines()
        except OSError:
            cache[path] = []
    return cache[path]


def vhdl_reports(out, files):
    """{(cycle, (file, line), severity, message)} of the assertion reports
    nvc made from statements of `files` (message "": the default one)."""
    paths = {os.path.basename(f): f for f in files}
    cache = {}
    lines = out.splitlines()
    reps = set()
    for i, l in enumerate(lines):
        m = re.match(r"\*\* (Note|Warning|Error|Failure): (\d+)(fs|ps|ns|us|ms|sec)"
                     r"\+\d+: (.*)$", l)
        if not m:
            continue
        loc = None
        for nl in lines[i + 1:i + 4]:
            n = re.search(r"(?: at |> )(\S+):(\d+)\s*$", nl)
            if n:
                loc = (os.path.basename(n.group(1)), int(n.group(2)))
                break
        if loc is None or loc[0] not in paths:
            continue
        src = _lines(paths[loc[0]], cache)
        if 0 < loc[1] <= len(src):
            c = re.search(r"-- (\S+):(\d+)\s*$", src[loc[1] - 1])
            if c:
                loc = (c.group(1), int(c.group(2)))
        t = int(m.group(2)) * TIME_FS[m.group(3)] / 10**6
        msg = "" if m.group(4) == "Assertion violation." else m.group(4)
        reps.add((int((t - 1) // 3), loc, SEVERITY[m.group(1)], msg))
    return reps


def sv_reports(out, files, dropped):
    """The same of Verilator's reports from statements of `files`, but the
    concurrent assertions the translation dropped."""
    names = {os.path.basename(f) for f in files}
    marks = [int(m.group(1)) for m in re.finditer(r"^tc_t\s+(\d+)", out, re.M)]
    if len(marks) < 2:
        return set()
    u = (marks[1] - marks[0]) / 3  # the testbench's time unit
    reps = set()
    for l in out.splitlines():
        m = re.match(r"^\[(\d+)\] (?:%(Error|Warning|Fatal)|-(Info)): (\S+):(\d+): "
                     r"(?:Assertion failed in )?[\w.$\[\]]+: (.*)$", l)
        if not m:
            continue
        loc = (os.path.basename(m.group(4)), int(m.group(5)))
        if loc[0] not in names or loc in dropped:
            continue
        t = (int(m.group(1)) - (marks[0] - 2 * u)) / u
        msg = "" if m.group(6) == "'assert' failed." else m.group(6)
        reps.add((int((t - 1) // 3), loc, SEVERITY[m.group(2) or m.group(3)],
                  msg))
    return reps


def four_state(reps, files):
    """The assertions of `reps` whose SystemVerilog line is of 4-state
    values."""
    paths = {os.path.basename(f): f for f in files}
    cache = {}
    res = set()
    for _, loc, _, _ in reps:
        src = _lines(paths.get(loc[0], ""), cache)
        if 0 < loc[1] <= len(src) and FOUR_STATE.search(src[loc[1] - 1]):
            res.add(loc)
    return res


def comb_asserts(files):
    """(file, line) of the assertions a translation holds in its postponed
    processes."""
    res = set()
    for f in files:
        with open(f, errors="replace") as h:
            for blk in re.findall(r"postponed process.*?end process;", h.read(),
                                  re.S):
                for m in re.finditer(r"^\s*assert .*-- (\S+):(\d+)\s*$", blk,
                                     re.M):
                    res.add((m.group(1), int(m.group(2))))
    return res


def translated_asserts(files):
    """(file, line) of the assertions a translation holds, from the
    comments that end them."""
    res = set()
    for f in files:
        with open(f, errors="replace") as h:
            for m in re.finditer(r"^\s*assert .*-- (\S+):(\d+)\s*$", h.read(),
                                 re.M):
                res.add((m.group(1), int(m.group(2))))
    return res


def dropped_assertions(files):
    """(file, line) of the concurrent assertions the translation dropped."""
    res = set()
    for f in files:
        with open(f, errors="replace") as h:
            for m in re.finditer(r"-- sv2vhd: dropped concurrent assertion "
                                 r"\(.*?\) at (\S+):(\d+)", h.read()):
                res.add((os.path.basename(m.group(1)), int(m.group(2))))
    return res


def sv_files(flist):
    base = os.path.dirname(flist)
    return [os.path.join(base, l.strip()) for l in open(flist) if l.strip()]


def _read_each(drive):
    return [d for d in drive]


# ------------------------------------------------------------------ cases
def map_libraries(opts):
    """The library of each file a library map (`-map`, `library <name>
    <file>, ...;`) puts in a library other than work: {path: name}."""
    libs = {}
    for i, o in enumerate(opts[:-1]):
        if o != "-map":
            continue
        m = opts[i + 1]
        text = re.sub(r"//[^\n]*", "", open(m).read())
        for name, paths in re.findall(r"\blibrary\s+(\w+)\s+([^;]*);",
                                      text):
            if name.lower() == "work":
                continue
            for f in paths.split(","):
                f = f.strip()
                if f:
                    libs[os.path.normpath(os.path.join(
                        os.path.dirname(m), f))] = name.lower()
    return libs


class Case:
    def __init__(self, name, files, top, opts=(), ref_files=None,
                 ref_top=None):
        self.name = name
        self.files = files
        self.top = top
        self.opts = list(opts)
        self.ref_files = ref_files or files
        self.ref_top = ref_top or top
        # The library of each file not in work, from the -map options.
        self.libs = map_libraries(self.opts)


def mixed_case(d):
    """A MixedLangCob case: its batch.txt line, and its golden.vhd."""
    d = os.path.abspath(d)
    name = os.path.basename(d)
    batch = os.path.join(os.path.dirname(d), "batch.txt")
    line = None
    for l in open(batch):
        if re.search(r"-cd\s+" + re.escape(name) + r"\s", l):
            line = l
    args = shlex.split(line)
    args = args[2:]  # -cd name
    files, opts, i = [], [], 0
    while i < len(args):
        a = args[i]
        if a in ("-l",):
            i += 2
            continue
        if a in ("-parse", "-nocache", "-nobuiltin", "-nonote", "-noinfo",
                 "-elabuhdm", "-synth"):
            i += 1
            continue
        if a.startswith("-") or a.startswith("+"):
            opts.append(a)
            if a in ("-map", "-vhdlcond", "-P", "-top", "--top"):
                opts.append(args[i + 1])
                i += 1
            i += 1
            continue
        files.append(os.path.join(d, a))
        i += 1
    # The top: the SV module the golden describes.
    golden = os.path.join(d, "golden.vhd")
    gtext = open(golden).read()
    ge = re.search(r"\bentity\s+(\w+)\s+is", gtext, re.I).group(1)
    top = re.sub(r"_golden$", "", ge)
    nvcl = re.search(r"--\s*nvc:\s*(.*)", gtext)
    ref = [os.path.join(d, x) for x in nvcl.group(1).split()] if nvcl else \
        [golden]
    return Case(name, files, top, opts, ref, ge)


def check(case, surelog, work):
    cd = os.path.join(work, case_dir(case.name))
    shutil.rmtree(cd, ignore_errors=True)
    os.makedirs(cd)
    res = {"case": case.name}
    base = ["-parse", "-nocache", "-nobuiltin", "-nonote"] + case.opts
    # translate
    out = os.path.join(cd, "sv")
    rc, log = run([surelog] + base + ["-vhd2sv", "-o", out] + case.files,
                  cwd=cd)
    with open(os.path.join(cd, "translate.log"), "w") as f:
        f.write(log)
    refusals = re.findall(r"\[ERR:UH0771\][^\n]*", log)
    if refusals:
        res["translate"] = "refused"
        res["detail"] = refusals[0]
        return res
    if surelog_errors(log):
        res["translate"] = "error"
        res["detail"] = next((l for l in log.splitlines() if "[ERR:" in l),
                             "")
        return res
    flist = os.path.join(out, "translated.f")
    if not os.path.isfile(flist):
        res["translate"] = "crash"
        res["detail"] = f"surelog exit status {rc}, no translated.f"
        return res
    res["translate"] = "ok"
    files = [os.path.join(out, l.strip()) for l in open(flist) if l.strip()]
    # The top as each side spells it (`entity TESTCASE` is the translation's
    # `module TESTCASE`, given as testcase).
    ot = find_top(case.files, case.top)
    tt = find_top(files, case.top)
    # reparse
    rc, log = run([surelog, "-parse", "-nocache", "-nobuiltin", "-nonote",
                   "-noinfo", "-elabuhdm", "-synth", "-top", tt.sl,
                   "-o", os.path.join(cd, "sl_trans")] + files, cwd=cd)
    with open(os.path.join(cd, "reparse.log"), "w") as f:
        f.write(log)
    res["reparse"] = "ok" if surelog_errors(log) == 0 else "FAIL"
    # lint
    rc, log = run([VERILATOR, "--lint-only", "-Wno-fatal", "--top-module",
                   tt.sl] + files, cwd=cd)
    with open(os.path.join(cd, "lint.log"), "w") as f:
        f.write(log)
    # Errors in the translated files fail; errors only in the SystemVerilog
    # sources copied as they are say Verilator does not take the original.
    translated = {os.path.join(out, l.strip()) for l in open(flist)
                  if l.strip().endswith(".sv") and not any(
                      os.path.basename(src) == os.path.basename(l.strip())
                      for src in case.files)}
    errs = re.findall(r"%Error[^:]*: ([^:]+):\d+", log)
    if any(e in translated for e in errs):
        res["lint"] = "FAIL"
    elif errs or (rc != 0 and "%Error" in log):
        res["lint"] = "orig-error"
    else:
        res["lint"] = "ok"
    res["lint_warnings"] = len(re.findall(r"%Warning", log))
    # original UHDM
    rc, log = run([surelog, "-parse", "-nocache", "-nobuiltin", "-nonote",
                   "-noinfo", "-elabuhdm", "-synth", "-top", ot.sl,
                   "-o", os.path.join(cd, "sl_orig")] + case.opts +
                  case.files, cwd=cd)
    orig_uhdm = os.path.join(cd, "sl_orig", "slpp_all", "surelog.uhdm")
    trans_uhdm = os.path.join(cd, "sl_trans", "slpp_all", "surelog.uhdm")
    ports = yosys_ports(orig_uhdm, ot.ys, os.path.join(cd, "ports_orig"))
    sv_ports = yosys_ports(trans_uhdm, tt.ys,
                           os.path.join(cd, "ports_trans"))
    if ports is None or sv_ports is None:
        res["formal"] = "error"
        res["cosim"] = "error"
        res["detail"] = "yosys could not read a design"
        return res
    clocked = any(is_clock(n) for (n, d, w) in ports)
    otypes = vhdl_port_types(case.files, ot.name)[0] or {}
    wrapper = gold_wrapper(ports, sv_ports, otypes,
                           os.path.join(cd, "gold_w.il"))
    res["formal"] = formal(orig_uhdm, trans_uhdm, ot.ys, clocked,
                           os.path.join(cd, "formal.log"), wrapper,
                           gate_top=tt.ys)
    if res["formal"] != "proven":
        # The control: the original against a second read of itself, by
        # the same script.  When it fails too, the miter cannot decide.
        gw = None
        if wrapper:
            gw = os.path.join(cd, "gate_w.il")
            with open(wrapper) as f:
                text = f.read()
            with open(gw, "w") as f:
                f.write(text.replace("module \\gold_w", "module \\gate_w")
                        .replace("cell \\gold \\u", "cell \\gate \\u"))
        res["control"] = formal(orig_uhdm, orig_uhdm, ot.ys, clocked,
                                os.path.join(cd, "control.log"), wrapper,
                                gw)
        # The translation read by another front end (yosys read_verilog):
        # tells a reader defect on the SystemVerilog side from a wrong
        # translation.
        res["formal_rv"] = formal(orig_uhdm,
                                  os.path.join(cd, "sv", "translated.f"),
                                  ot.ys, clocked,
                                  os.path.join(cd, "formal_rv.log"), wrapper,
                                  gate_top=tt.ys)
    # cosim
    rtypes, rfile, prefix = vhdl_port_types(case.ref_files, case.ref_top)
    if rtypes is None:
        res["cosim"] = "n/a"
        res["detail"] = "no VHDL reference top"
        return res
    ref_ports = ports
    if case.ref_top != case.top:
        # The golden's own ports.
        rc, log = run([surelog, "-parse", "-nocache", "-nobuiltin", "-nonote",
                       "-noinfo", "-elabuhdm", "-synth", "-top", case.ref_top,
                       "-o", os.path.join(cd, "sl_gold")] + case.ref_files,
                      cwd=cd)
        ref_ports = yosys_ports(
            os.path.join(cd, "sl_gold", "slpp_all", "surelog.uhdm"),
            case.ref_top, os.path.join(cd, "ports_gold"))
        if ref_ports is None:
            res["cosim"] = "error"
            res["detail"] = "golden not read"
            return res
    st, det = cosim(cd, case.ref_files, case.ref_top, rtypes,
                    context_clause(prefix), flist, tt.name, ref_ports,
                    sv_ports, case.libs)
    res["cosim"] = st
    res["detail"] = det
    return res


def check_sv(case, surelog, work):
    """-sv2vhd: the SystemVerilog original against its VHDL translation."""
    cd = os.path.join(work, case_dir(case.name))
    shutil.rmtree(cd, ignore_errors=True)
    os.makedirs(cd)
    res = {"case": case.name}
    base = ["-parse", "-nocache", "-nobuiltin", "-nonote"] + case.opts
    out = os.path.join(cd, "vhd")
    rc, log = run([surelog] + base + ["-sv2vhd", "-o", out] + case.files,
                  cwd=cd)
    with open(os.path.join(cd, "translate.log"), "w") as f:
        f.write(log)
    refusals = re.findall(r"\[ERR:UH0771\][^\n]*", log)
    if refusals:
        res["translate"] = "refused"
        res["detail"] = refusals[0]
        return res
    if surelog_errors(log):
        res["translate"] = "error"
        res["detail"] = next((l for l in log.splitlines() if "[ERR:" in l),
                             "")
        return res
    flist = os.path.join(out, "translated.f")
    if not os.path.isfile(flist):
        res["translate"] = "crash"
        res["detail"] = f"surelog exit status {rc}, no translated.f"
        return res
    res["translate"] = "ok"
    files = [os.path.join(out, l.strip()) for l in open(flist) if l.strip()]
    # The top as each side spells it (`module \\1dff` is the translation's
    # `entity \\1dff\\`, `module ADD_SUB` its add_sub).
    ot = find_top(case.files, case.top)
    tt = find_top(files, case.top)
    # reparse
    rc, log = run([surelog, "-parse", "-nocache", "-nobuiltin", "-nonote",
                   "-noinfo", "-elabuhdm", "-synth", "-top", tt.sl,
                   "-o", os.path.join(cd, "sl_trans")] + files, cwd=cd)
    with open(os.path.join(cd, "reparse.log"), "w") as f:
        f.write(log)
    res["reparse"] = "ok" if surelog_errors(log) == 0 else "FAIL"
    # lint: nvc analyses and elaborates the translation.
    # nvc's -e takes no extended identifier (`\\1dff\\`): such a top is
    # analysed here, and elaborated by the test bench of cosim.
    lib = os.path.join(cd, "nvc_lint")
    rc, log = run([NVC, "--std=2008", f"--work=work:{lib}", "-a"] +
                  [f for f in files if f.endswith((".vhd", ".vhdl"))] +
                  ([] if tt.name.startswith("\\") else ["-e", tt.name]),
                  cwd=cd)
    with open(os.path.join(cd, "lint.log"), "w") as f:
        f.write(log)
    res["lint"] = "ok" if rc == 0 else "FAIL"
    # formal: the original (gold) against the translation (gate)
    rc, log = run([surelog, "-parse", "-nocache", "-nobuiltin", "-nonote",
                   "-noinfo", "-elabuhdm", "-synth", "-top", ot.sl,
                   "-o", os.path.join(cd, "sl_orig")] + case.opts +
                  case.files, cwd=cd)
    orig_uhdm = os.path.join(cd, "sl_orig", "slpp_all", "surelog.uhdm")
    trans_uhdm = os.path.join(cd, "sl_trans", "slpp_all", "surelog.uhdm")
    ports = yosys_ports(orig_uhdm, ot.ys, os.path.join(cd, "ports_orig"))
    vports = yosys_ports(trans_uhdm, tt.ys,
                         os.path.join(cd, "ports_trans"))
    if ports is None or vports is None:
        res["formal"] = "error"
        res["cosim"] = "error"
        res["detail"] = "yosys could not read a design"
        return res
    clocked = any(is_clock(n) for (n, d, w) in ports)
    wrapper = gold_wrapper(ports, vports, {}, os.path.join(cd, "gold_w.il"))
    res["formal"] = formal(orig_uhdm, trans_uhdm, ot.ys, clocked,
                           os.path.join(cd, "formal.log"), wrapper,
                           gate_top=tt.ys)
    if res["formal"] != "proven":
        gw = None
        if wrapper:
            gw = os.path.join(cd, "gate_w.il")
            with open(wrapper) as f:
                text = f.read()
            with open(gw, "w") as f:
                f.write(text.replace("module \\gold_w", "module \\gate_w")
                        .replace("cell \\gold \\u", "cell \\gate \\u"))
        res["control"] = formal(orig_uhdm, orig_uhdm, ot.ys, clocked,
                                os.path.join(cd, "control.log"), wrapper, gw)
        # Of initial values (`signal x : t := ...`), the logic from zero.
        if clocked and res["formal"] == "FAIL" and any(
                re.search(r"^\s*signal\s.*:=", open(f).read(), re.M)
                for f in files if f.endswith(".vhd")):
            res["formal_noinit"] = formal(
                orig_uhdm, trans_uhdm, ot.ys, clocked,
                os.path.join(cd, "formal_noinit.log"), wrapper, noinit=True,
                gate_top=tt.ys)
    # Of X or Z literals in the translation (or of --xz): their bits
    # compared too.
    if res["formal"] == "proven" and (FORCE_XZ or any(
            re.search(r"'[XZ]'|\"[01XZ]*[XZ][01XZ]*\"", open(f).read())
            for f in files if f.endswith(".vhd")
            and not f.endswith("sv2vhd_pkg.vhd"))):
        res["formal_xz"] = formal(orig_uhdm, trans_uhdm, ot.ys, clocked,
                                  os.path.join(cd, "formal_xz.log"), wrapper,
                                  xz=True, gate_top=tt.ys)
    # cosim: the translation under nvc, the original under Verilator.
    rtypes, rfile, prefix = vhdl_port_types(files, tt.name)
    if rtypes is None:
        res["cosim"] = "n/a"
        res["detail"] = "no VHDL top in the translation"
        return res
    of = os.path.join(cd, "orig.f")
    with open(of, "w") as f:
        f.write("\n".join(os.path.abspath(x) for x in case.files) + "\n")
    st, det = cosim(cd, files, tt.name, rtypes, context_clause(prefix), of,
                    ot.name, vports, ports)
    res["cosim"] = st
    res["detail"] = det
    return res


def main():
    global YOSYS, PLUGIN, VERILATOR, NVC, FORCE_XZ
    ap = argparse.ArgumentParser()
    ap.add_argument("--surelog", required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--json")
    ap.add_argument("--map", action="append", default=[])
    ap.add_argument("mode", choices=["vhdl", "sv", "mixed", "suite"])
    ap.add_argument("args", nargs="+")
    ap.add_argument("--yosys", default=YOSYS)
    ap.add_argument("--plugin", default=PLUGIN)
    ap.add_argument("--verilator", default=VERILATOR)
    ap.add_argument("--nvc", default=NVC)
    ap.add_argument("--xz", action="store_true",
                    help="run the X/Z formal check of every proven "
                    "SystemVerilog case")
    a = ap.parse_args()
    FORCE_XZ = a.xz
    YOSYS, PLUGIN, VERILATOR, NVC = a.yosys, a.plugin, a.verilator, a.nvc
    for opt, tool in (("--yosys", YOSYS), ("--verilator", VERILATOR),
                      ("--nvc", NVC)):
        if shutil.which(tool) is None:
            sys.exit(f"translate_check.py: {tool} not found; give {opt} "
                     "or set its environment variable")
    surelog = os.path.abspath(a.surelog)
    work = os.path.abspath(a.work)
    os.makedirs(work, exist_ok=True)
    cases = []
    if a.mode == "vhdl":
        top = a.args[0]
        files = [os.path.abspath(f) for f in a.args[1:]]
        cases.append(Case(top, files, top, [
            x for m in a.map for x in ("-map", os.path.abspath(m))]))
    elif a.mode == "sv":
        top = a.args[0]
        files = [os.path.abspath(f) for f in a.args[1:]]
        c = Case(top, files, top)
        c.sv = True
        cases.append(c)
    elif a.mode == "mixed":
        for d in a.args:
            cases.append(mixed_case(d))
    else:
        for sf in a.args:
            base = os.path.dirname(os.path.abspath(sf))
            for l in open(sf):
                l = l.split("#")[0].strip()
                if not l:
                    continue
                w = l.split()
                if w[0] == "mixed":
                    cases.append(mixed_case(os.path.join(base, w[1])))
                elif w[0] == "sv":
                    files = [os.path.join(base, f) for f in w[2:]]
                    c = Case(w[1], files, w[1])
                    c.sv = True
                    cases.append(c)
                else:
                    # `-map <file>` puts files in other libraries.
                    files, opts, i = [], [], 2
                    while i < len(w):
                        if w[i] == "-map" and i + 1 < len(w):
                            opts += ["-map", os.path.join(base, w[i + 1])]
                            i += 2
                            continue
                        files.append(os.path.join(base, w[i]))
                        i += 1
                    cases.append(Case(w[1], files, w[1], opts))
    # One work directory per case: a second case of the same top gets a
    # suffix.
    seen = {}
    for c in cases:
        k = seen.get(c.name, 0)
        seen[c.name] = k + 1
        if k:
            c.name = f"{c.name}_{k + 1}"
    results = []
    for c in cases:
        r = (check_sv if getattr(c, "sv", False) else check)(c, surelog,
                                                             work)
        results.append(r)
        print(f"{r['case']:40s} translate={r.get('translate')} "
              f"reparse={r.get('reparse', '-')} lint={r.get('lint', '-')} "
              f"formal={r.get('formal', '-')} "
              + (f"control={r['control']} " if "control" in r else "")
              + (f"formal_rv={r['formal_rv']} " if "formal_rv" in r else "")
              + (f"formal_noinit={r['formal_noinit']} "
                 if "formal_noinit" in r else "")
              + (f"formal_xz={r['formal_xz']} " if "formal_xz" in r else "")
              + f"cosim={r.get('cosim', '-')} "
              f"{r.get('detail', '')}", flush=True)
    n = len(results)
    tr = sum(r["translate"] == "ok" for r in results)
    rf = sum(r["translate"] == "refused" for r in results)
    eq = sum(r.get("formal") == "proven" for r in results)
    cs = sum(r.get("cosim") == "equal" for r in results)
    ctl = [r["case"] for r in results if r["translate"] == "ok" and
           r.get("formal") != "proven" and r.get("control") == "proven"]
    bad = [r["case"] for r in results if r["translate"] == "ok" and (
        r.get("reparse") != "ok" or r.get("lint") == "FAIL" or
        r.get("formal") in ("FAIL",) or r.get("cosim") == "FAIL")]
    print(f"\n| cases | translated | named refusal | formally equivalent "
          f"| cosim equal |\n|---|---|---|---|---|\n| {n} | {tr} | {rf} | "
          f"{eq} | {cs} |")
    if bad:
        print("translated but not verified: " + " ".join(bad))
    if ctl:
        print("control proven, translation not: " + " ".join(ctl))
    if a.json:
        with open(a.json, "w") as f:
            json.dump(results, f, indent=1)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
