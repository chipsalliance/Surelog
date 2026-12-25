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

"""Scripted MCP sessions against surelog-mcp (docs/mcp.md).

Runs the server over stdio on the fixtures next to this script -- pure SV,
pure VHDL, and mixed designs in both directions and through two nested
relays -- and checks every tool's JSON answers.  Standard library only.

    mcp_session_test.py --server build/bin/surelog-mcp [-k substring] [-v]
"""

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))

# fixture -> Surelog command line
FIXTURES = {
    "sv": ["leaf.sv", "top.sv"],
    "vhdl": ["leaf.vhd", "top.vhd", "-top", "top"],
    "mx_sv_vhdl": ["vreg.vhd", "top.sv"],
    "mx_vhdl_sv": ["sreg.sv", "vtop.vhd", "-top", "vtop"],
    "mx_relay_svs": ["sleaf.sv", "vmid.vhd", "top.sv"],
    "mx_relay_vsv": ["vleaf.vhd", "smid.sv", "vtop.vhd", "-top", "vtop"],
}


class Failure(Exception):
    pass


class Client:
    """A minimal MCP client: newline-delimited JSON-RPC 2.0 over stdio."""

    def __init__(self, exe, verbose=False):
        self.verbose = verbose
        self.proc = subprocess.Popen(
            [exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL if not verbose else None, text=True)
        self.next_id = 0
        init = self.request("initialize", {
            "protocolVersion": "2025-06-18", "capabilities": {},
            "clientInfo": {"name": "mcp_session_test", "version": "1"}})
        expect(init["result"]["protocolVersion"] == "2025-06-18",
               "protocol version")
        self.notify("notifications/initialized")

    def notify(self, method, params=None):
        self._send({"jsonrpc": "2.0", "method": method,
                    "params": params or {}})

    def request(self, method, params=None):
        self.next_id += 1
        self._send({"jsonrpc": "2.0", "id": self.next_id, "method": method,
                    "params": params or {}})
        line = self.proc.stdout.readline()
        if not line:
            raise Failure("the server closed its output")
        reply = json.loads(line)
        expect(reply.get("id") == self.next_id, "reply id")
        return reply

    def _send(self, msg):
        self.proc.stdin.write(json.dumps(msg) + "\n")
        self.proc.stdin.flush()

    def call(self, tool, **args):
        """A tool's JSON result; raises on an error result."""
        r = self.call_raw(tool, **args)
        if r["isError"]:
            raise Failure(f"{tool}({args}) failed: {r['content'][0]['text']}")
        out = json.loads(r["content"][0]["text"])
        if self.verbose:
            print(f"  {tool} {json.dumps(args)} ->\n    {json.dumps(out)[:2000]}")
        expect(out.get("revision", "").startswith("r"),
               f"{tool}: every result carries the revision")
        return out

    def call_raw(self, tool, **args):
        return self.request("tools/call",
                            {"name": tool, "arguments": args})["result"]

    def error_of(self, tool, **args):
        r = self.call_raw(tool, **args)
        expect(r["isError"], f"{tool}({args}) should fail")
        return r["content"][0]["text"]

    def close(self):
        self.proc.stdin.close()
        self.proc.wait(timeout=30)


def expect(cond, what):
    if not cond:
        raise Failure(what)


def eq(got, want, what):
    if got != want:
        raise Failure(f"{what}: got {got!r}, want {want!r}")


def text_at(path, span):
    """The bytes a span covers, read from the file itself."""
    with open(path, "rb") as f:
        data = f.read()
    a, b = span["bytes"]
    return data[a:b].decode("latin-1")


def check_span(fixture_dir, span, want_text, what):
    expect(span is not None, f"{what}: no span")
    eq(text_at(os.path.join(fixture_dir, span["file"]), span), want_text,
       f"{what}: span text")


def load(c, fixture, extra=None, cwd=None):
    r = c.call("load_design", args=FIXTURES[fixture] + (extra or []),
               cwd=cwd or os.path.join(HERE, fixture))
    bad = (r["diagnostics"]["error"] + r["diagnostics"]["fatal"] +
           r["diagnostics"]["syntax"])
    if bad:
        found = c.call("diagnostics", severity="error")["diagnostics"]
        raise Failure(f"{fixture}: compiles cleanly: {bad} errors: "
                      + "; ".join(f"{d.get('file')}:{d.get('line')}: "
                                  f"{d['message']}" for d in found))
    return r


def param(inst, name):
    for p in inst["parameters"]:
        if p["name"].lower() == name.lower():
            return p
    raise Failure(f"{inst['path']}: no parameter {name}")


def port(inst, name):
    for p in inst["ports"]:
        if p["name"].lower() == name.lower():
            return p
    raise Failure(f"{inst['path']}: no port {name}")


def paths_of(tree):
    out = []
    for n in tree:
        out.append(n["path"])
        out += paths_of(n.get("children", []))
    return out


# ------------------------------------------------------------- navigation

def test_protocol(c):
    eq(c.request("ping")["result"], {}, "ping")
    names = {t["name"] for t in c.request("tools/list")["result"]["tools"]}
    for t in ["load_design", "list_tops", "hierarchy", "instance", "find",
              "declaration", "references", "drivers", "loads", "source",
              "object_at", "diagnostics", "files", "preview_edit",
              "apply_edit", "recompile"]:
        expect(t in names, f"tools/list has {t}")
    expect("no design loaded" in c.error_of("list_tops"),
           "a query before load_design is refused")
    err = c.request("bogus/method")
    eq(err["error"]["code"], -32601, "unknown method")


def instance_checks(c, fixture, parent, lang_parent, lang_child, child_def,
                    actual_d, fast_d_range, slow_d_range):
    """u_fast / u_slow under `parent`: the shape every two-instance fixture
    shares, whatever the languages."""
    d = os.path.join(HERE, fixture)
    fast = c.call("instance", path=f"{parent}.u_fast")
    eq(fast["language"], lang_child, f"{fixture}: u_fast's language")
    eq(fast["definition"], child_def, f"{fixture}: u_fast's definition")
    eq(fast["parent"], parent, f"{fixture}: u_fast's parent")
    if lang_child == "VHDL":
        eq(fast["architecture"], "rtl", f"{fixture}: the architecture")
        expect("architecture_span" in fast["definition_source"],
               f"{fixture}: architecture span")
    expect("span" in fast["definition_source"], f"{fixture}: definition span")
    w = param(fast, "W")
    eq(w["value"], "8", f"{fixture}: u_fast W")
    expect(w["status"] in ("overridden", "relayed"), f"{fixture}: W override")
    eq(w["default_text"], "4", f"{fixture}: W's written default")
    pd = port(fast, "d")
    eq(pd["direction"], "input", f"{fixture}: d direction")
    eq(pd["bounds"]["width"], 8, f"{fixture}: u_fast.d width")
    eq(pd["bounds"]["text"], fast_d_range, f"{fixture}: u_fast.d bounds")
    eq(pd["connection"]["actual"], actual_d, f"{fixture}: u_fast.d actual")
    check_span(d, pd["connection"]["actual_span"], actual_d,
               f"{fixture}: u_fast.d actual span")
    eq(pd["connection"]["form"], "named", f"{fixture}: named association")
    expect(pd["connection"]["bound_to"].endswith("." + actual_d),
           f"{fixture}: bound_to")
    # The range as written, not the value.
    expect("W" in pd["range_text"], f"{fixture}: range text {pd['range_text']}")
    slow = c.call("instance", path=f"{parent}.u_slow")
    sd = port(slow, "d")
    eq(sd["bounds"]["width"], 4, f"{fixture}: u_slow.d width")
    eq(sd["bounds"]["text"], slow_d_range, f"{fixture}: u_slow.d bounds")
    expect(sd["connection"]["form"] in ("ordered", "positional"),
           f"{fixture}: positional association")
    eq(sd["connection"]["actual"], "data4", f"{fixture}: u_slow.d actual")
    check_span(d, sd["connection"]["actual_span"], "data4",
               f"{fixture}: u_slow.d actual span")
    # Both instances share one declaration of d.
    eq(pd["decl_span"], sd["decl_span"], f"{fixture}: one declaration of d")
    return fast, slow


def test_sv(c):
    load(c, "sv")
    tops = c.call("list_tops")["tops"]
    eq([t["path"] for t in tops], ["top"], "sv tops")
    h = c.call("hierarchy")["hierarchy"]
    eq(paths_of(h), ["top", "top.u_fast", "top.u_slow", "top.g[0]",
                     "top.g[0].u", "top.g[1]", "top.g[1].u"], "sv hierarchy")
    fast, slow = instance_checks(c, "sv", "top", "SV", "SV", "leaf", "data",
                                 "[7:0]", "[3:0]")
    eq(param(slow, "W")["status"], "default", "u_slow W is defaulted")
    g = c.call("instance", path="top.g[1].u")
    eq(g["text_shared_with"], ["top.g[0].u"],
       "a generated instance shares its text with its siblings")
    eq(port(g, "d")["connection"]["actual"], "mixed[4*i+:4]",
       "a select as actual")
    # depth / limit
    h1 = c.call("hierarchy", depth=0)["hierarchy"][0]
    eq(h1.get("children_omitted"), 4, "depth 0 omits the children")
    eq(c.call("hierarchy", path="top.g[0]")["hierarchy"][0]["children"][0]
       ["path"], "top.g[0].u", "hierarchy from a generate scope")
    # find
    f = c.call("find", pattern="^u_", kind="instance")
    eq(sorted(m["path"] for m in f["matches"]),
       ["top.u_fast", "top.u_slow"], "find instances")
    f = c.call("find", pattern="mixed", kind="signal")
    eq([m["path"] for m in f["matches"]], ["top.mixed"], "find a signal")
    check_span(os.path.join(HERE, "sv"), f["matches"][0]["span"], "mixed",
               "find: the signal's name span")
    eq(c.call("find", pattern="leaf", kind="definition")["matches"][0]
       ["language"], "SV", "find a definition")
    eq(c.call("find", pattern=".", limit=2)["truncated"], True,
       "find truncates")
    # declaration
    dd = c.call("declaration", path="top.u_fast.d")
    eq(dd["decl_text"], "input  logic [W-1:0] d", "sv decl text")
    eq(dd["range_text"], "[W-1:0]", "sv written range")
    eq(dd["bounds"]["text"], "[7:0]", "sv effective range")
    eq(c.call("declaration", path="top.u_slow.d")["bounds"]["text"], "[3:0]",
       "the same declaration at width 4")
    dm = c.call("declaration", path="leaf")
    expect(dm["text"].startswith("module leaf"), "a definition's text")
    dw = c.call("declaration", path="top.u_fast.W")
    eq(dw["value"], "8", "a parameter's value")
    eq(dw["decl_text"], "parameter int W = 4", "a parameter's declaration")
    # references / drivers / loads
    r = c.call("references", path="top.mixed")
    eq(len(r["drivers"]), 1, "mixed has one driver")
    eq(r["drivers"][0]["statement_text"], "assign mixed = data ^ backup;",
       "the driver's statement")
    eq(sorted(l["instance"] for l in r["loads"]),
       ["top.g[0].u", "top.g[1].u"], "mixed's loads are the generate ports")
    expect(all(l.get("select") for l in r["loads"]), "loads through a select")
    expect(r["complete"], "a complete search")
    q = c.call("drivers", path="top.u_fast.q")
    eq(q["drivers"][0]["via"], "nonblocking_assign", "q's driver")
    check_span(os.path.join(HERE, "sv"), q["drivers"][0]["ref_span"], "q",
               "the driver's reference")
    expect("loads" not in q, "drivers lists drivers only")
    clk = c.call("references", path="top.u_fast.clk")
    eq(clk["sensitivity"][0]["via"], "event_control", "a clock")
    eq(clk["drivers"][0]["parent_connection"]["actual"], "clk",
       "an input is driven by the parent's actual")
    ld = c.call("loads", path="top.data")
    expect(any(l.get("instance") == "top.u_fast" for l in ld["loads"]),
           "data is read by u_fast")
    expect("drivers" not in ld, "loads lists loads only")
    # source / object_at / files / diagnostics
    s = c.call("source", file="top.sv", line=7)
    expect(s["text"].strip().startswith("leaf #(.W(8)) u_fast"),
           "source by line")
    expect(s["content_hash"].startswith("fnv1a64:"), "content hash")
    s2 = c.call("source", file="top.sv", start=350, end=356)
    eq(s2["text"], "u_fast", "source by byte range")
    o = c.call("object_at", file="top.sv", line=7, col=40)
    eq(o["nodes"][0]["kind"], "reference", "innermost node")
    expect(any(x.get("instance") == "top.u_fast" and x["type"] == "ref_obj"
               for x in o["objects"]), "the elaborated reference")
    expect(any(x.get("view") == "folded" for x in o["objects"]),
           "the folded reference")
    files = c.call("files")["files"]
    eq([f["file"] for f in files], ["leaf.sv", "top.sv"], "files in order")
    diag = c.call("diagnostics")
    expect(all(d["severity"] == "warning" for d in diag["diagnostics"]),
           "sv: warnings only")
    expect(any("timescale" in d["message"] for d in diag["diagnostics"]),
           "diagnostic messages are formatted")
    # A stale revision is refused.
    expect("stale" in c.error_of("instance", path="top", revision="r0"),
           "a stale revision is refused")
    expect("no instance" in c.error_of("instance", path="top.nosuch"),
           "an unknown path")


def test_vhdl(c):
    load(c, "vhdl")
    h = c.call("hierarchy")["hierarchy"]
    eq(paths_of(h), ["top", "top.u_fast", "top.u_slow"], "vhdl hierarchy")
    eq(h[0]["architecture"], "rtl", "the top's architecture")
    fast, slow = instance_checks(c, "vhdl", "top", "VHDL", "VHDL", "leaf",
                                 "data", "7 downto 0", "3 downto 0")
    w = param(fast, "W")
    eq(w["written_name"], "W", "VHDL names as written")
    check_span(os.path.join(HERE, "vhdl"), w["override_span"], "8",
               "the generic map actual")
    eq(param(slow, "W")["status"], "default", "u_slow W defaulted")
    dd = c.call("declaration", path="top.u_fast.d")
    eq(dd["decl_text"], "d   : in std_logic_vector(W - 1 downto 0)",
       "vhdl decl text")
    eq(dd["range_text"], "W - 1 downto 0", "vhdl written range")
    eq(dd["bounds"]["text"], "7 downto 0", "vhdl effective range")
    de = c.call("declaration", path="leaf")
    eq([a["name"] for a in de["architectures"]], ["rtl"],
       "an entity's architectures")
    # A VHDL name is case-insensitive.
    eq(c.call("declaration", path="TOP.U_FAST.D")["path"], "top.u_fast.d",
       "case-insensitive VHDL path")
    q = c.call("references", path="top.u_fast.q")
    eq(q["drivers"][0]["via"], "nonblocking_assign", "process driver")
    eq(q["loads"][0]["parent_connection"]["actual"], "q8",
       "an output is read by the parent")
    clk = c.call("references", path="top.u_fast.clk")
    vias = sorted(s["via"] for s in clk["sensitivity"])
    eq(vias, ["clock_test", "event_control"], "sensitivity list and edge")
    m = c.call("references", path="top.mixed")
    eq(m["drivers"][0]["statement_text"], "mixed <= data xor backup;",
       "a concurrent assignment")
    f = c.call("find", pattern="^w$", kind="parameter")
    eq(len(f["matches"]), 2, "find generics")
    o = c.call("object_at", file="top.vhd", line=19, col=33)
    expect(any(n["kind"] == "vhdl_named_assoc" for n in o["nodes"]),
           "a port map association")
    files = c.call("files")["files"]
    eq({f["language"] for f in files}, {"VHDL"}, "vhdl files")
    eq(c.call("diagnostics")["diagnostics"], [], "vhdl: no diagnostics")


def test_mx_sv_vhdl(c):
    """SV parent, VHDL child: the representative design."""
    load(c, "mx_sv_vhdl")
    h = c.call("hierarchy")["hierarchy"]
    eq([(n["path"], n["language"]) for n in [h[0]] + h[0]["children"]],
       [("top", "SV"), ("top.u_fast", "VHDL"), ("top.u_slow", "VHDL")],
       "languages across the boundary")
    fast, slow = instance_checks(c, "mx_sv_vhdl", "top", "SV", "VHDL", "vreg",
                                 "data", "7 downto 0", "3 downto 0")
    # The parent's actual in SV, the formal in VHDL.
    pd = port(fast, "d")
    eq(pd["connection"]["actual_bounds"]["text"], "[7:0]",
       "the SV actual's own range")
    eq(pd["decl"], "d   : in std_logic_vector(W - 1 downto 0)",
       "the VHDL formal")
    d = c.call("references", path="top.u_fast.d")
    eq(d["drivers"][0]["parent_connection"]["actual"], "data",
       "the SV actual drives the VHDL port")
    eq(d["loads"][0]["via"], "nonblocking_assign", "read in the process")
    data = c.call("loads", path="top.data")
    eq(data["loads"][0]["child_language"], "VHDL", "an SV signal read by VHDL")


def test_mx_vhdl_sv(c):
    """VHDL parent, SV child, through a component."""
    load(c, "mx_vhdl_sv")
    fast, slow = instance_checks(c, "mx_vhdl_sv", "vtop", "VHDL", "SV",
                                 "sreg", "data", "[7:0]", "[3:0]")
    expect("component_span" in fast["definition_source"],
           "the component declaration")
    eq(fast["component"], "sreg", "the component name")
    w = param(fast, "W")
    eq(w["status"], "relayed", "W relays N")
    eq(w["override_text"], "2*N", "the written generic actual")
    eq(w["relayed_from"], [{"parameter": "N", "value": "4"}], "relayed from N")
    eq(param(slow, "W")["override_form"], "positional", "generic map (4)")
    q = c.call("drivers", path="vtop.u_fast.q")
    check_span(os.path.join(HERE, "mx_vhdl_sv"), q["drivers"][0]["ref_span"],
               "q", "the SV driver")
    data = c.call("loads", path="vtop.data")
    eq(data["loads"][0]["child_language"], "SV", "a VHDL signal read by SV")


def relay_checks(c, fixture, top, mid_lang, leaf_lang, top_param):
    load(c, fixture)
    h = c.call("hierarchy")["hierarchy"]
    eq(paths_of(h), [top, f"{top}.u_mid", f"{top}.u_mid.u_leaf"],
       f"{fixture}: hierarchy")
    mid = c.call("instance", path=f"{top}.u_mid")
    leaf = c.call("instance", path=f"{top}.u_mid.u_leaf")
    eq(mid["language"], mid_lang, f"{fixture}: middle language")
    eq(leaf["language"], leaf_lang, f"{fixture}: leaf language")
    wm, wl = param(mid, "W"), param(leaf, "W")
    eq((wm["status"], wm["value"]), ("relayed", "6"), f"{fixture}: mid W")
    eq(wm["relayed_from"][0]["parameter"], top_param, f"{fixture}: from top")
    eq((wl["status"], wl["value"]), ("relayed", "6"), f"{fixture}: leaf W")
    eq(wl["relayed_from"][0]["parameter"].upper(), "W", f"{fixture}: from mid")
    eq(port(leaf, "a")["bounds"]["width"], 6, f"{fixture}: leaf width")
    eq(port(mid, "a")["bounds"]["width"], 6, f"{fixture}: mid width")
    r = c.call("references", path=f"{top}.u_mid.a")
    eq(r["loads"][0]["instance"], f"{top}.u_mid.u_leaf",
       f"{fixture}: the middle passes a down")
    eq(r["drivers"][0]["parent_connection"]["actual"], "a",
       f"{fixture}: and receives it from the top")


def test_mx_relay_svs(c):
    relay_checks(c, "mx_relay_svs", "top", "VHDL", "SV", "TW")


def test_mx_relay_vsv(c):
    relay_checks(c, "mx_relay_vsv", "vtop", "SV", "VHDL", "TW")


def test_diagnostics(c):
    """Errors with locations, in each language and across the boundary."""
    tmp = tempfile.mkdtemp(prefix="mcp_diag_")
    try:
        files = {
            "bad.sv": "module top(input logic a, output logic y);\n"
                      "  assign y = a +;\nendmodule\n",
            "bad.vhd": "entity top is port (a : in bit; y : out bit); end;\n"
                       "architecture rtl of top is\nbegin\n"
                       "  y <= a and ;\nend;\n",
            "mx.sv": "module top(input logic a, output logic y);\n"
                     "  ventity u (.a(a), .y(y));\nendmodule\n",
            "mx.vhd": "entity v2 is port (a : in bit; y : out bit); end;\n"
                      "architecture rtl of v2 is begin y <= a; end;\n",
        }
        for name, text in files.items():
            with open(os.path.join(tmp, name), "w") as f:
                f.write(text)
        for args, sev, line, word in [
                (["bad.sv"], "syntax", 2, "Syntax"),
                (["bad.vhd", "-top", "top"], "syntax", 4, "Syntax"),
                (["mx.sv", "mx.vhd"], "warning", 2, "ventity")]:
            r = c.call("load_design", args=args, cwd=tmp)
            ds = c.call("diagnostics")["diagnostics"]
            hit = [d for d in ds if word in d["message"]]
            expect(hit, f"{args}: a diagnostic about {word}: {ds}")
            eq(hit[0]["line"], line, f"{args}: its line")
            eq(hit[0]["severity"], sev, f"{args}: its severity")
        # A clean design whose source view has internal errors (Surelog
        # #4632, a VHDL record aggregate) reads as clean.
        with open(os.path.join(tmp, "agg.vhd"), "w") as f:
            f.write("entity agg is port (q : out bit_vector(3 downto 0));\n"
                    "end;\narchitecture rtl of agg is\n"
                    "  type rec_t is record a : bit_vector(3 downto 0);\n"
                    "  end record;\n"
                    "  constant c : rec_t := (a => (others => '0'));\n"
                    "begin\n  q <= c.a;\nend;\n")
        r = c.call("load_design", args=["agg.vhd", "-top", "agg"], cwd=tmp)
        eq(r["diagnostics"]["error"], 0, "no design error")
        n = r["diagnostics"].get("source_view_internal", 0)
        eq(c.call("diagnostics", severity="error")["total"], 0,
           "internal errors are not listed by default")
        eq(c.call("diagnostics", severity="error",
                  source_view_internal=True)["total"], n,
           "listed on request")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# ------------------------------------------------------- edit / recompile

def file_hash(c, name):
    return c.call("source", file=name, max_bytes=1)["content_hash"]


def hashes(c):
    return {f["file"]: f["content_hash"] for f in c.call("files")["files"]}


def replace_span(c, span, text):
    return {"file": span["file"], "start": span["bytes"][0],
            "end": span["bytes"][1], "text": text,
            "expected_hash": file_hash(c, span["file"])}


def changed(rc):
    return {c["path"]: c for c in rc["changes"]["instances_changed"]}


def reconnect_d(c, fixture, parent, child_lang):
    """The representative edit: reconnect u_fast.d from data to backup.
    Only the parent's actual changes; the child's file, the second instance
    and both widths stay."""
    d = os.path.join(HERE, fixture)
    before = hashes(c)
    fast = c.call("instance", path=f"{parent}.u_fast")
    span = port(fast, "d")["connection"]["actual_span"]
    eq(text_at(os.path.join(d, span["file"]), span), "data", "the actual")
    edit = replace_span(c, span, "backup")
    pv = c.call("preview_edit", edits=[edit])
    expect(pv["ok"], "the preview is clean")
    eq(len(pv["files"]), 1, "one file changes")
    diff = pv["files"][0]["diff"]
    eq(sum(1 for l in diff.splitlines() if l.startswith("-") and
           not l.startswith("---")), 1, "one line removed")
    expect("backup" in [l for l in diff.splitlines()
                        if l.startswith("+") and not l.startswith("+++")][0],
           "the new line reads backup")
    imp = pv["edits"][0]["impact"]
    eq(imp["instantiation_of"], [f"{parent}.u_fast"],
       "the edit is u_fast's instantiation, not u_slow's")
    expect("warning" not in imp, "no shared-text warning")
    eq(pv["unchanged_files"], len(before) - 1, "every other file untouched")
    # The child's declaration is the same object for both instances.
    eq(port(fast, "d")["decl_span"],
       port(c.call("instance", path=f"{parent}.u_slow"), "d")["decl_span"],
       "both instances use one declaration")
    ap = c.call("apply_edit", edits=[edit])
    eq(ap["applied"], 1, "applied")
    eq(ap["pending_edits"], [span["file"]], "pending until recompiled")
    # The same edit again is stale now.
    expect("stale" in c.error_of("apply_edit", edits=[edit]),
           "a second apply with the old hash is refused")
    rc = c.call("recompile")
    eq(rc["revision"], "r2", "a new revision")
    eq(rc["previous_revision"], "r1", "the old one")
    ch = changed(rc)
    eq(list(ch), [f"{parent}.u_fast"], "only u_fast changed")
    eq(ch[f"{parent}.u_fast"]["ports"]["d"]["actual"], ["data", "backup"],
       "the new binding")
    eq(rc["changes"]["instances_removed"], [], "nothing removed")
    expect("seconds" in rc["timing"], "timed")
    after = hashes(c)
    for f, h in before.items():
        if f != span["file"]:
            eq(after[f], h, f"{f} is byte-identical")
    expect(after[span["file"]] != before[span["file"]], "the parent changed")
    fast2 = c.call("instance", path=f"{parent}.u_fast", revision="r2")
    eq(port(fast2, "d")["connection"]["actual"], "backup", "now backup")
    eq(port(fast2, "d")["bounds"]["width"], 8, "u_fast.d still 8 bits")
    eq(fast2["language"], child_lang, "the child keeps its language")
    slow2 = c.call("instance", path=f"{parent}.u_slow")
    eq(port(slow2, "d")["connection"]["actual"], "data4", "u_slow intact")
    eq(port(slow2, "d")["bounds"]["width"], 4, "u_slow.d still 4 bits")
    expect("stale" in c.error_of("instance", path=f"{parent}.u_fast",
                                 revision="r1"),
           "r1 handles are stale")
    expect("pending_edits" not in fast2, "nothing pending after recompile")
    r = c.call("references", path=f"{parent}.backup")
    expect(any(l.get("instance") == f"{parent}.u_fast" for l in r["loads"]),
           "backup now feeds u_fast")


def test_edit_mx_sv_vhdl(c):
    load(c, "mx_sv_vhdl")
    reconnect_d(c, "mx_sv_vhdl", "top", "VHDL")


def test_edit_mx_vhdl_sv(c):
    load(c, "mx_vhdl_sv")
    reconnect_d(c, "mx_vhdl_sv", "vtop", "SV")
    # The SV parameter and its relayed generic are intact.
    w = param(c.call("instance", path="vtop.u_fast"), "W")
    eq((w["status"], w["value"]), ("relayed", "8"), "W still relays 2*N")


def test_edit_sv(c):
    load(c, "sv")
    reconnect_d(c, "sv", "top", "SV")
    # A parameter override: u_fast W 8 -> 6.
    w = param(c.call("instance", path="top.u_fast"), "W")
    c.call("apply_edit", edits=[replace_span(c, w["override_span"], "6")])
    ch = changed(c.call("recompile"))
    eq(ch["top.u_fast"]["parameters"]["W"], ["8", "6"], "W changed")
    eq(ch["top.u_fast"]["ports"]["d"]["bounds"], ["[7:0]", "[5:0]"],
       "d narrowed")
    # Text shared by generate siblings, and a shared definition.
    g = c.call("instance", path="top.g[0].u")
    pv = c.call("preview_edit", edits=[replace_span(
        c, port(g, "q")["connection"]["actual_span"], "qg[1-i]")])
    eq(sorted(pv["edits"][0]["impact"]["instantiation_of"]),
       ["top.g[0].u", "top.g[1].u"], "both generated instances")
    expect("shared by 2" in pv["edits"][0]["impact"]["warning"],
           "the generate-sibling warning")
    leaf = c.call("declaration", path="top.u_fast.d")
    pv = c.call("preview_edit", edits=[replace_span(c, leaf["name_span"],
                                                    "d")])
    eq(pv["edits"][0]["impact"]["definition_instance_count"], 4,
       "the definition has four instances")
    expect("definition of leaf" in pv["edits"][0]["impact"]["warning"],
           "the shared-definition warning")


def test_edit_vhdl(c):
    load(c, "vhdl")
    reconnect_d(c, "vhdl", "top", "VHDL")
    w = param(c.call("instance", path="top.u_fast"), "W")
    c.call("apply_edit", edits=[replace_span(c, w["override_span"], "6")])
    ch = changed(c.call("recompile"))
    eq(ch["top.u_fast"]["parameters"]["w"], ["8", "6"], "W changed")
    eq(ch["top.u_fast"]["ports"]["d"]["bounds"], ["7 downto 0",
                                                  "5 downto 0"], "d narrowed")


def relay_edit(c, fixture, top, lo, hi):
    """Change the top's value: the widths refresh through both crossings."""
    load(c, fixture)
    tw = param(c.call("instance", path=top), "TW")
    eq(tw["default_text"], "6", "the written default")
    c.call("apply_edit", edits=[replace_span(c, tw["default_span"], "10")])
    ch = changed(c.call("recompile"))
    for path in [top, f"{top}.u_mid", f"{top}.u_mid.u_leaf"]:
        expect(path in ch, f"{path} changed")
        vals = list(ch[path]["parameters"].values())
        eq(vals, [["6", "10"]], f"{path}: the relayed value")
    eq(ch[f"{top}.u_mid.u_leaf"]["ports"]["a"]["bounds"], lo,
       "the leaf's width across two boundaries")
    eq(ch[f"{top}.u_mid"]["ports"]["a"]["bounds"], hi,
       "the middle's width across one")


def test_edit_relay_svs(c):
    relay_edit(c, "mx_relay_svs", "top", ["[5:0]", "[9:0]"],
               ["5 downto 0", "9 downto 0"])


def test_edit_relay_vsv(c):
    relay_edit(c, "mx_relay_vsv", "vtop", ["5 downto 0", "9 downto 0"],
               ["[5:0]", "[9:0]"])


def test_edit_conflicts(c):
    """A bad set of edits changes nothing, in any language."""
    load(c, "mx_vhdl_sv")
    before = hashes(c)
    h_v, h_s = file_hash(c, "vtop.vhd"), file_hash(c, "sreg.sv")
    good = {"file": "vtop.vhd", "start": 0, "end": 0, "text": "-- x\n",
            "expected_hash": h_v}
    for bad, why in [
            ({"file": "sreg.sv", "start": 0, "end": 1, "text": "",
              "expected_hash": "fnv1a64:0000000000000000"}, "stale"),
            ({"file": "sreg.sv", "start": 5, "end": 999999, "text": "",
              "expected_hash": h_s}, "outside"),
            ({"file": "nosuch.sv", "start": 0, "end": 0, "text": "",
              "expected_hash": h_s}, "no file"),
            ({"file": "sreg.sv", "start": 0, "end": 0, "text": ""},
             "expected_hash"),
            ({"file": "vtop.vhd", "start": 0, "end": 0, "text": "-- y\n",
              "expected_hash": h_v}, "overlapping")]:
        msg = c.error_of("apply_edit", edits=[good, bad])
        expect(why in msg and "nothing was changed" in msg,
               f"rejected for {why}: {msg}")
        expect(not c.call("preview_edit", edits=[good, bad])["ok"],
               f"the preview flags {why}")
    eq(hashes(c), before, "no file changed")
    expect("pending_edits" not in c.call("list_tops"), "nothing pending")
    # Overlapping ranges inside one file.
    msg = c.error_of("apply_edit", edits=[
        {"file": "sreg.sv", "start": 10, "end": 20, "text": "a",
         "expected_hash": h_s},
        {"file": "sreg.sv", "start": 15, "end": 25, "text": "b",
         "expected_hash": h_s}])
    expect("overlapping" in msg, "overlapping ranges")


def test_edit_write(c):
    """write: true writes the edited file, and only it."""
    tmp = tempfile.mkdtemp(prefix="mcp_write_")
    try:
        d = os.path.join(tmp, "mx_vhdl_sv")
        shutil.copytree(os.path.join(HERE, "mx_vhdl_sv"), d)
        orig = {f: open(os.path.join(d, f), "rb").read()
                for f in os.listdir(d)}
        load(c, "mx_vhdl_sv", cwd=d)
        fast = c.call("instance", path="vtop.u_fast")
        span = port(fast, "d")["connection"]["actual_span"]
        c.call("apply_edit", edits=[replace_span(c, span, "backup")],
               write=True)
        new = open(os.path.join(d, "vtop.vhd"), "rb").read()
        a, b = span["bytes"]
        eq(new, orig["vtop.vhd"][:a] + b"backup" + orig["vtop.vhd"][b:],
           "the written file is the original with one span replaced")
        eq(open(os.path.join(d, "sreg.sv"), "rb").read(), orig["sreg.sv"],
           "the SV child is untouched")
        expect(not any(f.endswith(".tmp") for f in os.listdir(d)),
               "no temporary left")
        rc = c.call("recompile", measure_cold=True)
        eq(rc["timing"]["cold_process_status"], 0, "the cold reference runs")
        expect("cold_note" not in rc["timing"], "the edit was on disk")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


TESTS = [test_protocol, test_sv, test_vhdl, test_mx_sv_vhdl, test_mx_vhdl_sv,
         test_mx_relay_svs, test_mx_relay_vsv, test_diagnostics,
         test_edit_sv, test_edit_vhdl, test_edit_mx_sv_vhdl,
         test_edit_mx_vhdl_sv, test_edit_relay_svs, test_edit_relay_vsv,
         test_edit_conflicts, test_edit_write]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--server", required=True)
    ap.add_argument("-k", default="")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args()
    failed = 0
    for t in TESTS:
        if a.k not in t.__name__:
            continue
        c = Client(a.server, a.v)
        try:
            t(c)
            print(f"PASS {t.__name__}")
        except Exception:  # noqa: BLE001 -- report every failure
            failed += 1
            print(f"FAIL {t.__name__}")
            traceback.print_exc(limit=2)
        finally:
            c.close()
    print(f"{'FAILED' if failed else 'OK'}: {failed} failing")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
