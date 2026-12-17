# surelog-mcp: an MCP server for Surelog designs

`surelog-mcp` is a [Model Context Protocol](https://modelcontextprotocol.io)
server. It compiles a SystemVerilog, VHDL or mixed-language design with
Surelog, keeps the elaborated UHDM design in memory, and answers questions
about it: the hierarchy, an instance's parameters and connections, where
something is declared, who drives a signal, what a source position is.

Every answer points at the source. A span is a file and a byte range, taken
from the design's [source view](source_view.md), so an LLM client can quote
the text, and edit exactly those bytes.

## Running it

`surelog-mcp` is built with Surelog (CMake option `SURELOG_BUILD_MCP`, on by
default; not built on Windows). It lands next to the `surelog` binary, in
`build/bin`, and it finds the precompiled IEEE library the same way.

It speaks MCP over stdio: JSON-RPC 2.0, one message per line. Surelog's own
output goes to stderr, so stdout carries only protocol messages.

### Registering it with Claude Code

```
claude mcp add surelog -- /path/to/build/bin/surelog-mcp
```

Then ask Claude to load a design, for example: *"Load the design with
`surelog-mcp`: files rtl/vreg.vhd and rtl/top.sv, in /work/proj. What is
u_fast.d connected to, and how wide is it?"*.

Any other MCP client works the same way: start the binary and talk to it
over its stdin and stdout.

### A session by hand

```
$ build/bin/surelog-mcp
{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"me","version":"1"}}}
{"jsonrpc":"2.0","method":"notifications/initialized"}
{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"load_design","arguments":{"args":["vreg.vhd","top.sv"],"cwd":"/work/proj"}}}
```

Each tool's result is one JSON object, in the `text` of the result's
content. A failure is a result with `"isError": true` and a message.

## Conventions

**Revisions.** Every compile makes a new revision, `r1`, `r2`, .... Every
result carries `"revision"`. Every tool also takes an optional `revision`
argument. When it names a revision that is not the current one, the call is
refused as *stale*. A path, span or hash from an older design is never
answered silently from a newer one.

**Paths.** A path is the hierarchical instance path without the library:
`top`, `top.u_fast`, `top.g[1].u`. A generate scope is a path component, the
way UHDM names it (`g[1]`). A member is appended to its scope's path:
`top.u_fast.d`. A VHDL name is lowercase in UHDM, so a path is matched
without regard to case when the exact spelling is not found. A
`work@top.u_fast` full name is accepted too.

**Spans.** A span is:

```json
{"file": "top.sv", "at": "6:39-6:43", "bytes": [315, 319]}
```

- `file` is relative to the design's `cwd` when the file is under it;
  otherwise it is absolute;
- `at` is `line:col-line:col`, 1-based, the end exclusive, columns in bytes;
- `bytes` is the half-open byte range `[start, end)` into the file as
  Surelog read it. This range is what an edit replaces.

**Languages.** Each instance says whether it is `SV` or `VHDL`, its library
and, for VHDL, its architecture. An instance of a VHDL entity under an SV
parent is `VHDL`; its connections are written in the parent's language.

**Size.** Results are compact JSON. Lists take a `limit` and say
`"truncated": true` when they are cut.

## Tools

The examples use `src/mcp/tests/mx_sv_vhdl`: an SV top with two instances of
a VHDL entity.

```systemverilog
// top.sv
vreg #(.W(8)) u_fast (.clk(clk), .d(data), .q(q8));
vreg          u_slow (clk, data4, q4);
```

```vhdl
-- vreg.vhd
entity vreg is
  generic (W : natural := 4);
  port (clk : in std_logic;
        d   : in std_logic_vector(W - 1 downto 0);
        q   : out std_logic_vector(W - 1 downto 0));
end entity;
```

### load_design

Compiles the design: parse, elaboration, and the source view. The arguments
are a Surelog command line, as given to `surelog`: files, `-top`, `-D`,
`+incdir+`, `-map`, `--work=`, `-vhdlcond`, `-f`, and so on. `surelog-mcp`
adds `-parse -elabuhdm -sourceview` itself.

```json
{"args": ["vreg.vhd", "top.sv"], "cwd": "/work/proj"}
```
```json
{"revision": "r1", "compile_seconds": 0.078,
 "tops": [{"path": "top", "kind": "instance", "definition": "top",
           "language": "SV", "library": "work",
           "span": {"file": "top.sv", "at": "3:1-8:10", "bytes": [102, 381]}}],
 "instances": 3, "files": 2,
 "diagnostics": {"fatal": 0, "syntax": 0, "error": 0, "warning": 1}}
```

`file_list` (a `.f` file) can replace `args`. Loading again replaces the
design.

### list_tops

The top-level instances. A VHDL entity or SV module bound below another unit
is not a top.

### hierarchy

The instance tree from the tops, or from `path`, `depth` levels down (default
3), at most `limit` nodes (default 200).

```json
{"path": "top", "kind": "instance", "definition": "top", "language": "SV", ...,
 "children": [
   {"path": "top.u_fast", "kind": "instance", "definition": "vreg",
    "language": "VHDL", "library": "work", "architecture": "rtl",
    "span": {"file": "top.sv", "at": "6:17-6:53", "bytes": [293, 329]}},
   ...]}
```

A node's `span` is where it is instantiated. A generate scope has `kind`
`generate`. An instance of an SV module under a VHDL component
instantiation also has `component`.

### instance

One instance: its definition, its parameters / generics, its ports and their
connections.

```json
{"path": "top.u_fast"}
```
```json
{"path": "top.u_fast", "definition": "vreg", "language": "VHDL",
 "library": "work", "architecture": "rtl", "parent": "top",
 "definition_source": {"span": {"file": "vreg.vhd", "at": "5:1-10:12", ...},
                       "architecture_span": {"file": "vreg.vhd", ...}},
 "parameters": [
   {"name": "w", "written_name": "W", "value": "8",
    "decl_span": {"file": "vreg.vhd", "at": "6:12-6:13", ...},
    "default_text": "4", "status": "overridden", "override_text": "8",
    "override_form": "named",
    "override_span": {"file": "top.sv", "at": "6:13-6:14", ...}}],
 "ports": [
   {"name": "d", "direction": "input",
    "bounds": {"type": "std_logic_vector", "text": "7 downto 0", "width": 8},
    "decl": "d   : in std_logic_vector(W - 1 downto 0)",
    "range_text": "W - 1 downto 0",
    "connection": {"form": "named", "actual": "data",
                   "actual_span": {"file": "top.sv", "at": "6:39-6:43",
                                   "bytes": [315, 319]},
                   "assoc_span": {"file": "top.sv", "at": "6:36-6:44", ...},
                   "bound_to": "top.data",
                   "actual_bounds": {"type": "logic_typespec",
                                     "text": "[7:0]", "width": 8}}}, ...],
 "children": []}
```

**Parameters.** Each parameter or generic gives:

- `value`: the elaborated value at this instance;
- `default_text`: the default as written in the declaration;
- `status`:
  - `default`: not overridden here;
  - `overridden`: an override is written at the instance; `override_text`
    is its text, `override_span` its span, `override_form` `named`,
    `ordered` (SV) or `positional` (VHDL);
  - `relayed`: the override names a parameter of the parent;
    `relayed_from` lists them, with their values. Follow `relayed_from`
    upwards to trace a value through SV -> VHDL -> SV, or the reverse;
  - `local`: a localparam.

**Ports.** Each port gives:

- `direction`;
- `decl`: the declaration as written, with its span, and `range_text`, the
  range as written (`W - 1 downto 0`, `[W-1:0]`);
- `bounds`: the effective range at this instance: `text` in the port's own
  language (`7 downto 0`, `[7:0]`), and `width`;
- `connection`: what the parent wrote for it.
  - `form`: `named`, `ordered`, `dot_name` or `wildcard` (SV);
    `named` or `positional` (VHDL); `omitted` when nothing is written.
  - `actual`: the text, with `actual_span` and `assoc_span`.
  - `open`: true for `.p()` or `open`.
  - `bound_to`: the signal the actual elaborates to.
  - `actual_bounds`: the actual's own range, in its own language.

**Shared text.** `text_shared_with` lists the other instances whose
instantiation is the same text, for example the siblings of a generate loop.
An edit there changes all of them. A VHDL component instantiation also has
`definition_source.component_span`, the component declaration it binds
through.

### find

Searches by regular expression (ECMAScript, case-insensitive):
`{"pattern": "^u_", "kind": "instance"}`. `kind` is `any` (the default),
`definition`, `instance`, `signal`, `port` or `parameter`. Each match has its
path (or name) and its span.

### declaration

Where something is declared. `path` is a member path (`top.u_fast.d`), an
instance path, or a definition name (`vreg`).

```json
{"path": "top.u_fast.d", "kind": "port", "language": "VHDL",
 "direction": "input",
 "bounds": {"type": "std_logic_vector", "text": "7 downto 0", "width": 8},
 "origin": "shared",
 "name_span": {"file": "vreg.vhd", "at": "8:9-8:10", "bytes": [171, 172]},
 "decl_kind": "vhdl_port_decl",
 "decl_span": {"file": "vreg.vhd", "at": "8:9-8:50", "bytes": [171, 212]},
 "decl_text": "d   : in std_logic_vector(W - 1 downto 0)",
 "range_text": "W - 1 downto 0"}
```

`origin` is the source view's link origin. `shared` means the text is the
definition's, shared by every instance. A definition gives its whole text
and, for a VHDL entity, its architectures.

### references, drivers, loads

How a signal is used in its scope.

```json
{"path": "top.u_fast.d"}
```
```json
{"signal": "top.u_fast.d", "language": "VHDL",
 "drivers": [{"via": "port", "port": "d", "direction": "input",
              "parent": "top",
              "parent_connection": {"form": "named", "actual": "data", ...}}],
 "loads": [{"via": "nonblocking_assign",
            "ref_span": {"file": "vreg.vhd", "at": "16:12-16:13", ...},
            "statement_span": {"file": "vreg.vhd", "at": "14:3-18:15", ...},
            "statement_text": "process (clk) begin ...",
            "scope": "top.u_fast"}],
 "sensitivity": [],
 "complete": true,
 "notes": ["hierarchical references from other scopes are not searched"]}
```

An entry's `via` says how the signal is used:

| `via` | meaning |
|---|---|
| `continuous_assign` | an SV `assign`, a VHDL concurrent assignment; a driver on the left-hand side, a load on the right |
| `blocking_assign`, `nonblocking_assign` | inside a process: SV `=` / `<=`, VHDL variable `:=` / signal `<=` |
| `condition`, `case_selector` | read by an `if` / `case` |
| `event_control` | in a sensitivity list (`sensitivity`) |
| `clock_test` | in VHDL `rising_edge` / `falling_edge` (`sensitivity`) |
| `port_connection` | the actual of a child instance's port: a driver for an output, a load for an input. `child_language` says which side of a language boundary the child is on |
| `port` | the signal is a port of its instance: an input is driven by the parent's actual, an output is read by it (`parent_connection`) |
| `task_argument` | passed to a task: listed as both, and the search is not complete |
| `expression` | any other read |

A read or write through a select (`mixed[4*i+:4]`) has `"select": true`.

`complete` is `false` when the search crossed something it cannot see
through, and `notes` says what. An empty `drivers` list is reported as
undriven only when the search was complete. A signal written through a
hierarchical reference from another scope is never found; every result says
so. `drivers` and `loads` return only their own lists.

To follow a connection across a language boundary, use the `port_connection`
entry's `instance` and `port`, and continue from `instance.port`.

### source

The original bytes of a file: `{"file": "vreg.vhd", "line": 8}` (or
`end_line`), or `{"file": "top.sv", "start": 293, "end": 299}`. The result
has the text, its span, its language and `content_hash` (`fnv1a64:...`).
The text is capped at `max_bytes` (default 16384).

### object_at

What is at a position: `{"file": "top.sv", "line": 6, "col": 40}` (or
`offset`). `nodes` lists the source nodes covering it, innermost first.
`objects` lists the design objects linked to those nodes, with their link
origin and role. An `instance` names an elaborated object; `"view":
"folded"` marks one of the definition.

```json
{"nodes": [{"kind": "reference", "name": "data", ...},
           {"kind": "sv_named_conn", "name": "d", ...},
           {"kind": "sv_instance", "name": "u_fast", ...}, ...],
 "objects": [{"type": "ref_obj", "name": "data", "origin": "exact",
              "role": "expression", "node": "reference", "view": "folded"},
             {"type": "ref_obj", "name": "data", "origin": "shared",
              "role": "expression", "node": "reference",
              "instance": "top.u_fast"}, ...]}
```

### diagnostics

Surelog's messages, with `severity` (`fatal`, `syntax`, `error`, `warning`,
`note`), the formatted message, and the file and position. `severity` sets
the minimum level reported (default `warning`).

### files

The design's files, in build order, with their language, library, size and
content hash.

## Support matrix

Every tool works on SystemVerilog, VHDL and mixed designs, across the
boundary in both directions. The tests (`src/mcp/tests`, run by `ctest` as
`mcp/session`) check every tool on six designs:

| fixture | design |
|---|---|
| `sv` | SV only: named, ordered and generated instances |
| `vhdl` | VHDL only: named and positional entity instantiations |
| `mx_sv_vhdl` | an SV parent of a VHDL entity |
| `mx_vhdl_sv` | a VHDL parent of an SV module, through a component |
| `mx_relay_svs` | SV -> VHDL -> SV, a parameter relayed through both |
| `mx_relay_vsv` | VHDL -> SV -> VHDL, the same |

| tool | SV | VHDL | MX | limits |
|---|---|---|---|---|
| `load_design`, `list_tops`, `files`, `diagnostics` | yes | yes | yes | |
| `hierarchy` | yes | yes | yes | |
| `instance` | yes | yes | yes | interface ports and modports are listed as ports, without their members |
| `find` | yes | yes | yes | signals, ports and parameters of instances and generate scopes |
| `declaration` | yes | yes | yes | |
| `references` / `drivers` / `loads` | yes | yes | yes | one scope at a time; hierarchical references from other scopes are not searched; a task argument makes the result incomplete |
| `source`, `object_at` | yes | yes | yes | |

Known limits:

- **One design at a time.** `load_design` replaces it.
- **Spans need the source view.** A construct Surelog does not link has no
  span; see the known gaps in [source_view.md](source_view.md). A port's
  formal in a VHDL port map has no link of its own: the connection's span
  comes from the instance's association nodes.
- **Text-shared instances.** A generate loop's instances share one text;
  `instance` says so (`text_shared_with`).

## Tests

```
ctest -R mcp/session
python3 src/mcp/tests/mcp_session_test.py --server build/bin/surelog-mcp -v
```

`-k NAME` runs one test, `-v` prints every call and result.
