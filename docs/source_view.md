# The source view (`-sourceview`)

`surelog -sourceview` adds a **source view** to the UHDM database. The view holds:

- the exact bytes of every file Surelog read;
- the syntax nodes, preprocessor regions and include / macro occurrences found in those bytes;
- links from the design's objects (modules, ports, nets, instances, statements, ...) to their text.

A tool that reads the `.uhdm` can then edit the design *at the source*. It finds an object's text through its link, rewrites that byte range, and leaves every other byte (comments, white space, CRLF, BOM, Latin-1, `` `ifdef `` arms it never read) exactly as it was.

The data model (objects, kinds, origins, roles, the UHDM extension) is described in UHDM's [docs/source_view.md](https://github.com/chipsalliance/UHDM/blob/master/docs/source_view.md). This page covers:

- the option;
- what Surelog guarantees;
- six use models, with C++ that is compiled and run.

## The option

```
surelog -sourceview [-parse | -elabuhdm] ... files
```

- **Off by default.** Without `-sourceview` nothing is recorded, and the `.uhdm` is unchanged byte for byte.
- **It implies `-nocache`.** The view is recorded while files are preprocessed and parsed, so a cached parse would leave it empty.
- **It works for SystemVerilog, VHDL and mixed designs**, with `-D` / `+define+`, `+incdir+`, `-vhdlcond`, `-map` libraries, configurations, and `-filterprotected` (translate_off).

**What it costs:**

- **Memory and the database:** one copy of each file's bytes, plus a few records per declaration, identifier and directive.
- **Time:** a walk of the parse trees and one pass over the design's objects to link them. Parsing is not re-run.

| design | `.uhdm` without | with `-sourceview` | time without | with | peak memory without | with |
|---|---|---|---|---|---|---|
| NEORV32 (`third_party/tests/Neorv32`, VHDL, 54 files) | 8.1 MB | 13.1 MB (+61%) | 0.66 s | 0.80 s (+21%) | 213 MB | 248 MB |
| SweRV EH1 with UVM (`third_party/tests/CoresSweRV`, SystemVerilog) | 92.8 MB | 107.3 MB (+16%) | 5.06 s | 5.34 s (+6%) | 937 MB | 955 MB |

These numbers come from one run of each regression design, with `-elabuhdm -nocache` on both sides. A design with little elaborated content relative to its text, as in VHDL, pays more in proportion.

## What Surelog guarantees

**Bytes.** Every file Surelog read is in the view: sources, includes, and the synthetic `vhdl_sv_bind.sv` (`vpiSynthetic`). Each file's `vpiSourceContent` is the file on disk byte for byte, whatever its line endings, BOM, encoding or length, and `vpiContentHash` is its FNV-1a 64 hash. `uhdm-source-emit --check` verifies this against the disk, and `--out` writes the files back.

**Coverage.** Every byte that is neither white space nor a comment is covered by a node, a region (directive, conditional arm, inactive text, macro definition, filtered text) or an occurrence (include, macro call). `--check` verifies this.

**Names.** Every identifier is a node, spelled as written:

- `vpiSrcName` where it declares or names something, `vpiSrcReference` where it uses something;
- escaped SV identifiers keep their backslash, and VHDL names keep their case (the design object's name is lowercase).

**Exact links.** An `Exact` link, or a `Shared` one for an elaborated copy, which carries the instance path, goes to the object's own text:

| object | its text |
|---|---|
| module / interface / package / entity / architecture / configuration (definition) | the design unit |
| port, net, variable, parameter / generic, typedef / type, enum literal, function / task / subprogram | its name node. A VHDL subprogram links to both its package declaration and its body |
| instance (`module_inst`, `ref_module`) | its instance node (`u1 (...)`, `U1 : entity work.e ...`); its name node is inside |
| `ref_obj`, a select's base, a function / task call, an `import` | the reference node of the name |
| a constant folded from a parameter / generic | the reference node(s) it was folded from |
| range | its range node (`[7:0]`, `7 downto 0`) |
| continuous assignment, VHDL concurrent assignment, process | its statement node |

Every other object is `Containing`: it links to the smallest node around it, for example a statement inside a process, or a port seen from an instance's port map. A declaration or statement a macro builds is `Macro`: it links to the call `` `REG(q) ``, or to the body of a multi-line macro, which every expansion shares.

**Known gaps.** In each of these cases a tool must use the nodes rather than a link:

- **Override formals have no link of their own.** This covers SV `.P(v)` and VHDL `P => v`, and VHDL port-map formals (`A => x`). The elaborated override carries the declaration's location, and the VHDL port links `Containing` to the instance. The formal is found from the instance's node: SV's `NamedParam` / `NamedConn` children; VHDL's `GenericMap` / `PortMap` → `NamedAssoc` → `Formal`.
- **A type reference has no link** (`word_t x;`, `pkg::t x;`), because Surelog's `ref_typespec` has no location. It is found in the declaration node of the object whose type it is, as a reference spelled like the type.
- **Inactive arms are not parsed.** `vpiSrcInactive` text holds no nodes, so a rename must also handle it as text if it should apply to every configuration.
- **A macro call written inside another macro's body** has no occurrence; only its definition region holds it.
- **UHDM keeps no VHDL process label.** Renaming one changes the view and not the design.
- **A VHDL generic in a slice's bounds** was folded with no trace (#4603). It is now linked from the folded constant.

## Use models

The snippets below are sections of [`docs/source_view/source_view_examples.cpp`](source_view/source_view_examples.cpp), a program that needs only the UHDM library. Build it against a Surelog build tree:

```
B=build
g++ -std=c++20 -o source_view_examples docs/source_view/source_view_examples.cpp \
  -I$B/third_party/UHDM/generated -Ithird_party/UHDM/third_party/capnproto/c++/src \
  $B/third_party/UHDM/lib/libuhdm.a \
  $B/third_party/UHDM/third_party/capnproto/c++/src/capnp/libcapnp.a \
  $B/third_party/UHDM/third_party/capnproto/c++/src/kj/libkj.a -lpthread
```

The runs shown use this design (`top.sv` and `defs.svh`):

```systemverilog
// defs.svh
localparam int W = 4;
// top.sv
`define REG(n) logic [W-1:0] n
`include "defs.svh"
module top (input logic clk, input logic [W-1:0] d,
            output logic [W-1:0] q);
`ifdef FAST
  assign q = d;
`else
  `REG(stage);  // a comment
  always_ff @(posedge clk) stage <= d;
  assign q = stage;
`endif
endmodule
```

compiled with `surelog -parse -sourceview -nobuiltin -o out top.sv`.

### 1. Open a .uhdm, list the files, write them back

```cpp
// Restores a .uhdm and returns its source view (nullptr: none).
const source_view* openView(Serializer& serializer, const std::string& path) {
  for (vpiHandle h : serializer.Restore(path)) {
    const design* d = static_cast<const design*>(
        reinterpret_cast<const uhdm_handle*>(h)->object);
    if (d->Source_view() != nullptr) return d->Source_view();
  }
  return nullptr;
}
// 1. Lists the files and writes each back, byte for byte, under `dir`.
void listFiles(const source_view* v) {
  for (const source_file* f : *v->Source_files())
    std::cout << f->VpiFileOrder() << " " << f->VpiName() << " ("
              << f->VpiPhysicalPath() << ") language " << f->VpiLanguage()
              << " encoding " << f->VpiEncoding() << " " << f->VpiContentHash()
              << " " << f->VpiSourceContent().size() << " bytes"
              << (f->VpiSynthetic() ? " synthetic" : "") << "\n";
}

void writeFiles(const source_view* v, const fs::path& dir) {
  for (const source_file* f : *v->Source_files()) {
    // vpiPhysicalPath is absolute: re-root it under `dir`.
    const fs::path p = dir / fs::path(f->VpiPhysicalPath()).relative_path();
    fs::create_directories(p.parent_path());
    const std::string_view bytes = f->VpiSourceContent();  // a blob
    std::ofstream(p, std::ios::binary)
        .write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
  }
}
```

```
$ source_view_examples out/slpp_all/surelog.uhdm list
0 /work/top.sv (/work/top.sv) language 0 encoding 0 fnv1a64:adb0e4d2b6d8cb58 279 bytes
1 /work/defs.svh (/work/defs.svh) language 0 encoding 0 fnv1a64:a73d149b84e4afbf 22 bytes
```

`uhdm-source-emit --out DIR` does the same, and `--check` compares with the disk. Tests: `SourceViewBytes_test.cpp` (CRLF, CR, mixed endings, tabs, BOM, UTF-8, Latin-1, empty file, no final newline, a 70000-byte line, includes, the synthetic file).

### 2. From a design object to its source span

```cpp
// 2. The source text of a design object: its links, the exact ones first.
std::string_view textOf(const source_node* n) {
  return n->Source_file()->VpiSourceContent().substr(
      n->VpiStartOffset(), n->VpiEndOffset() - n->VpiStartOffset());
}

void printSpans(const source_view* v, std::string_view name) {
  for (const source_link* l : *v->Source_links()) {
    const any* o = l->Linked_object();
    if (o->VpiName() != name) continue;
    const source_node* n = l->Source_node();
    std::cout << UhdmName(o->UhdmType()) << " " << name << ": "
              << n->Source_file()->VpiName() << " [" << n->VpiStartOffset()
              << "," << n->VpiEndOffset() << ") origin " << l->VpiOriginKind()
              << " role " << l->VpiLinkRole() << " instance '"
              << l->VpiInstancePath() << "': \"" << textOf(n) << "\"\n";
  }
}
```

```
$ source_view_examples out/slpp_all/surelog.uhdm span stage
logic_net stage: /work/top.sv [176,187) origin 4 role 2 instance '': "`REG(stage)"
ref_obj stage: /work/top.sv [230,235) origin 1 role 8 instance '': "stage"
ref_obj stage: /work/top.sv [255,260) origin 1 role 8 instance '': "stage"
logic_var stage: /work/top.sv [176,187) origin 4 role 2 instance 'work@top': "`REG(stage)"
```

`stage` is declared by the macro call, so its links are `Macro` (4) to the call. The two uses are `Exact` (1) to their reference nodes. The elaborated copy carries `instance 'work@top'`. Tests: `SourceViewLinks_test.cpp` (every object kind, shared definitions with several instances, macro-built and included declarations, VHDL, a VHDL instance of an SV module).

### 3. Every span to edit for a rename

```cpp
// 3. Every span that spells a declaration: its name node, and the
// reference node of every object whose actual it is.
const any* referent(const any* o) {
  if (const auto* r = any_cast<const ref_obj*>(o)) return r->Actual_group();
  if (const auto* r = any_cast<const bit_select*>(o)) return r->Actual_group();
  if (const auto* r = any_cast<const part_select*>(o)) return r->Actual_group();
  if (const auto* r = any_cast<const indexed_part_select*>(o))
    return r->Actual_group();
  if (const auto* r = any_cast<const func_call*>(o)) return r->Function();
  if (const auto* r = any_cast<const task_call*>(o)) return r->Task();
  return nullptr;
}

struct Span {
  const source_file* file;
  uint32_t start;
  uint32_t end;
};

// Where a declaration spells `name`: its name node; or, for a declaration
// a macro builds (origin Macro: the node is the call `REG(stage)`), the
// name in the call's text, if it is written there once.
bool declarationSpan(const source_link* l, std::string_view name, Span& s) {
  const source_node* n = l->Source_node();
  if (n->VpiSourceKind() == vpiSrcName) {
    s = {n->Source_file(), n->VpiStartOffset(), n->VpiEndOffset()};
    return true;
  }
  if (l->VpiOriginKind() != vpiOriginMacro) return false;
  const std::string_view text = textOf(n);
  auto isId = [](char c) { return std::isalnum((unsigned char)c) || c == '_'; };
  size_t found = std::string_view::npos;
  for (size_t p = text.find(name); p != std::string_view::npos;
       p = text.find(name, p + 1)) {
    if ((p > 0 && isId(text[p - 1])) ||
        (p + name.size() < text.size() && isId(text[p + name.size()])))
      continue;
    if (found != std::string_view::npos) return false;  // ambiguous
    found = p;
  }
  if (found == std::string_view::npos) return false;  // in the macro body
  const uint32_t start = n->VpiStartOffset() + static_cast<uint32_t>(found);
  s = {n->Source_file(), start, start + static_cast<uint32_t>(name.size())};
  return true;
}

std::vector<Span> renameSpans(const source_view* v, std::string_view name) {
  // The declarations: the objects of that name that refer to nothing.
  std::set<const any*> decls;
  for (const source_link* l : *v->Source_links())
    if (l->Linked_object()->VpiName() == name &&
        referent(l->Linked_object()) == nullptr)
      decls.insert(l->Linked_object());
  // Where they are spelled, and the references to them; one per span.
  std::vector<Span> spans;
  std::set<std::pair<const source_file*, uint32_t>> seen;
  for (const source_link* l : *v->Source_links()) {
    const source_node* n = l->Source_node();
    Span s;
    if (decls.count(l->Linked_object()) != 0) {
      if (!declarationSpan(l, name, s)) continue;
    } else if (decls.count(referent(l->Linked_object())) != 0 &&
               n->VpiSourceKind() == vpiSrcReference) {
      s = {n->Source_file(), n->VpiStartOffset(), n->VpiEndOffset()};
    } else {
      continue;
    }
    if (seen.emplace(s.file, s.start).second) spans.push_back(s);
  }
  return spans;
}
```

```
$ source_view_examples out/slpp_all/surelog.uhdm refs stage
/work/top.sv [181,186)
/work/top.sv [230,235)
/work/top.sv [255,260)
```

Tests: `SourceViewEdit_test.cpp` renames one object of each kind (variable, parameter, package parameter, enum variable and literal, typedef, enum type, function, task, generate scope, instance, package; VHDL signal, generic, package constant, enum literal, type, function, process label, instance, a generic in slice bounds). Each test asserts that the spans are exactly the name's spellings in the code. Its helper `renameNodes()` (`src/SourceCompile/SourceViewTestUtil.h`) also covers overrides, type references and imports.

### 4. Rename: splice the bytes, recompile

```cpp
// 4. Renames: replaces every span, last first so the earlier offsets stay
// valid, and writes the edited files under `dir`.  Any byte outside the
// spans -- comments, white space, line endings, encoding -- is kept.
void rename(const source_view* v, std::string_view name, const std::string& to,
            const fs::path& dir) {
  std::map<const source_file*, std::vector<Span>> byFile;
  for (const Span& s : renameSpans(v, name)) byFile[s.file].push_back(s);
  writeFiles(v, dir);  // the untouched files too
  for (auto& [f, spans] : byFile) {
    std::sort(spans.begin(), spans.end(),
              [](const Span& a, const Span& b) { return a.start > b.start; });
    std::string bytes(f->VpiSourceContent());
    for (const Span& s : spans) bytes.replace(s.start, s.end - s.start, to);
    const fs::path p = dir / fs::path(f->VpiPhysicalPath()).relative_path();
    std::ofstream(p, std::ios::binary)
        .write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
    std::cout << p.string() << ": " << spans.size() << " spans\n";
  }
}
```

```
$ source_view_examples out/slpp_all/surelog.uhdm rename stage held_r ren
$ diff top.sv ren/.../top.sv
8,10c8,10
<   `REG(stage);  // a comment
<   always_ff @(posedge clk) stage <= d;
<   assign q = stage;
---
>   `REG(held_r);  // a comment
>   always_ff @(posedge clk) held_r <= d;
>   assign q = held_r;
$ surelog -parse -sourceview -nobuiltin -o out2 ren/.../top.sv
```

The comment, the macro call and every other byte are kept. Tests: `SourceTransform_test.cpp` checks each transform by recompiling and comparing the new design with the old one minus the intended change, and the untouched bytes with the originals:

- rename a signal everywhere, a module / entity with its instances, a port across the hierarchy;
- change a parameter / generic at one instance only;
- add a port and a connection to every instance (named and positional);
- delete a statement / process;
- insert a declaration;
- flip an `` `ifdef ``;
- edit a selected macro definition;
- wrap / unwrap translate_off;
- flip a VHDL range direction;
- edit inside an include and inside a macro body;
- keep BOM / CRLF / Latin-1 next to an edit.

### 5. Preprocessor-aware edits

```cpp
// 5. The preprocessor's records: conditional arms (which one was read, and
// under what predicate), inactive text, macro definitions and expansions,
// includes.
void printPreprocessor(const source_view* v) {
  for (const source_file* f : *v->Source_files()) {
    if (f->Source_regions() != nullptr)
      for (const source_region* r : *f->Source_regions())
        std::cout << f->VpiName() << " region " << r->VpiSourceKind() << " '"
                  << r->VpiName() << "' [" << r->VpiStartOffset() << ","
                  << r->VpiEndOffset() << ") group " << r->VpiRegionGroup()
                  << " selected " << r->VpiSelected() << " predicate '"
                  << r->VpiPredicate() << "'\n";
    if (f->Source_occurrences() != nullptr)
      for (const source_occurrence* o : *f->Source_occurrences()) {
        std::cout << f->VpiName() << " occurrence " << o->VpiSourceKind()
                  << " '" << o->VpiName() << "' [" << o->VpiStartOffset() << ","
                  << o->VpiEndOffset() << ")";
        if (o->Target_file() != nullptr)  // an include
          std::cout << " includes " << o->Target_file()->VpiName();
        if (const source_region* d = o->Definition())  // a macro expansion
          std::cout << " defined in " << d->Source_file()->VpiName() << " ["
                    << d->VpiStartOffset() << "," << d->VpiEndOffset() << ")";
        std::cout << "\n";
      }
  }
}
```

```
$ source_view_examples out/slpp_all/surelog.uhdm pp
/work/top.sv region 401 'ifdef' [140,151) group 1 selected 0 predicate 'FAST'
/work/top.sv region 402 '' [151,168) group 1 selected 0 predicate ''
/work/top.sv region 401 'else' [168,173) group 1 selected 1 predicate ''
/work/top.sv region 401 'endif' [262,268) group 1 selected 1 predicate ''
/work/top.sv region 403 'REG' [0,31) group 0 selected 1 predicate ''
/work/top.sv region 400 'include' [31,50) group 0 selected 1 predicate ''
/work/top.sv occurrence 500 'defs.svh' [31,50) includes /work/defs.svh
/work/top.sv occurrence 501 'REG' [176,187) defined in /work/top.sv [0,31)
```

The output reads as follows:

- **The `` `ifdef FAST `` group.** It is group 1. Its `ifdef` arm was not read (`selected 0`), so the text up to `` `else `` is inactive. The `` `else `` arm was read.
- **Flipping the branch.** To flip it, replace the `ifdef` region's text with `` `ifndef FAST `` (`SourceTransform.FlipIfdefBranch`).
- **Editing a macro.** An expansion's `Definition()` is the region of the `` `define `` it used. Editing that region's text changes every expansion (`EditSelectedMacroDefinition`, `EditInMacroBody`).
- **Editing an include.** An include occurrence names its target file, which has its own `source_file`. An object declared in the included file links to that file, so an edit through its link goes to the right file and offset (`EditInIncludedFile`).

Tests: `SourceViewPp_test.cpp`:

- nested `` `ifdef `` / `` `elsif `` / `` `else `` under four `-D` settings;
- macro definitions and calls, including nested calls, arguments and multi-line macros;
- includes;
- translate_off, SV and VHDL, with and without `-filterprotected`;
- VHDL conditional analysis under three `-vhdlcond` settings;
- VHDL libraries and configurations.

### 6. VHDL: names as written, conditional analysis

```cpp
// 6. VHDL: a design object's name is lowercase, its name node is spelled as
// written.
void printVhdlNames(const source_view* v) {
  for (const source_link* l : *v->Source_links()) {
    const source_node* n = l->Source_node();
    if (n->Source_file()->VpiLanguage() != vpiVhdlLanguage ||
        n->VpiSourceKind() != vpiSrcName ||
        l->VpiOriginKind() != vpiOriginExact)
      continue;
    std::cout << UhdmName(l->Linked_object()->UhdmType()) << " '"
              << l->Linked_object()->VpiName() << "' is written '" << textOf(n)
              << "' in " << n->Source_file()->VpiName() << " ("
              << n->Source_file()->VhpiLibLogicalNameP() << ")\n";
  }
}
```

With `c.vhd`:

```vhdl
entity Counter_E is port (Clk : in bit; Q : out bit); end;
architecture RTL of Counter_E is
  signal State_R : bit;
begin
`if MODE = "fast" then
  Q <= State_R;
`else
  Q <= not State_R;
`end
  process (Clk) begin if Clk'event and Clk = '1' then State_R <= not State_R; end if; end process;
end;
```

compiled with `surelog -parse -sourceview -nobuiltin -vhdlcond MODE=fast -o out c.vhd -top Counter_E`:

```
$ source_view_examples out/slpp_all/surelog.uhdm vhdl
logic_net 'clk' is written 'Clk' in /work/c.vhd (work)
logic_net 'q' is written 'Q' in /work/c.vhd (work)
logic_net 'state_r' is written 'State_R' in /work/c.vhd (work)
port 'clk' is written 'Clk' in /work/c.vhd (work)
ref_obj 'clk' is written 'Clk' in /work/c.vhd (work)
port 'q' is written 'Q' in /work/c.vhd (work)
ref_obj 'q' is written 'Q' in /work/c.vhd (work)
$ source_view_examples out/slpp_all/surelog.uhdm pp
/work/c.vhd region 401 'if' [122,144) group 1 selected 1 predicate 'MODE = "fast"'
/work/c.vhd region 401 'else' [161,166) group 1 selected 0 predicate ''
/work/c.vhd region 402 '' [167,186) group 1 selected 0 predicate ''
/work/c.vhd region 401 'end' [187,191) group 1 selected 1 predicate ''
```

The design object is `state_r` and the node is `State_R`, so an edit writes the spelling the user chose. The `` `if MODE = "fast" `` arm was read and the `` `else `` arm is inactive text, which is why `refs state_r` does not find the `State_R` in `Q <= not State_R;`. Tests: `SourceViewNodes_test.cpp` (`VhdlNamesAsWritten`, `VhdlReferences`, extended identifiers), `SourceViewPp_test.cpp` (`VhdlConditionalAnalysis*`, `VhdlCaseAsWritten`, `VhdlLibraries`).

## Tests

| file | covers |
|---|---|
| `src/SourceCompile/SourceViewBytes_test.cpp` | bytes, encodings, hashes, file order, includes, the synthetic file |
| `src/SourceCompile/SourceViewNodes_test.cpp` | node kinds, nesting, names as written, references |
| `src/SourceCompile/SourceViewLinks_test.cpp` | links per object kind, origins, roles, instance paths |
| `src/SourceCompile/SourceViewPp_test.cpp` | conditionals, macros, includes, translate_off, VHDL conditional analysis, libraries, configurations |
| `src/SourceCompile/SourceViewEdit_test.cpp` | a rename per object kind, recompiled |
| `src/SourceCompile/SourceTransform_test.cpp` | source transforms, recompiled and compared |
| `src/SourceCompile/SourceStore_test.cpp` | the recorder itself |

Every test compiles with `-sourceview`, restores the `.uhdm` through `Serializer::Restore`, checks the view's invariants, and checks that `uhdm-source-emit --check` and `--out` round-trip.
