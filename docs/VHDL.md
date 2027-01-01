# VHDL-2019 support (Alpha)

Surelog reads VHDL (IEEE 1076-2019) and mixed VHDL / SystemVerilog designs
and lowers them into the same UHDM model as SystemVerilog, so a tool that
reads UHDM through VPI reads a VHDL design without a VHDL front-end of its
own.

**Status: Alpha, in active development.** The grammar covers VHDL-2019. The
UHDM lowering covers the synthesizable core of the language; the constructs
it does not lower yet are reported as errors (`UH0700` unsupported
expression, `UH0701` unsupported statement, `UH0705` unsupported data type),
never silently dropped. The open gaps are tracked as
[issues titled `VHDL: ...`](https://github.com/chipsalliance/Surelog/issues?q=is%3Aissue+is%3Aopen+VHDL+in%3Atitle).

## Usage

A file with the extension `.vhd` or `.vhdl` is VHDL; every other source is
SystemVerilog. Both can be given on one command line:

```bash
surelog -parse -elabuhdm pkg.vhd counter.vhd top.vhd            # VHDL only
surelog -parse -elabuhdm pkg.vhd vreg.vhd top.sv                # SV instantiates VHDL
surelog -parse -elabuhdm sv_lib.sv vtop.vhd                     # VHDL instantiates SV
surelog -parse -elabuhdm -top neorv32_top rtl/core/*.vhd        # choose the top
```

* **Order.** Design units are found across all files before anything is
  built, so the files need not be given in dependency order.
* **Top.** `-top <entity>` selects the top; without it, every entity nothing
  instantiates is a top.
* **Libraries.** Sources are analyzed into `work` unless a library map
  assigns them elsewhere: `-map lib.map` with lines such as
  `library ieee ieee/*.vhd;`. A package is looked up in the library its
  `use` clause names, so `ieee.numeric_std` and `work.numeric_std` are
  different packages.
* **`--work=<lib>`** (as in GHDL) analyzes the VHDL files that follow it on
  the command line into `<lib>`, up to the next `--work`. An entity of
  library `<lib>` is the UHDM definition `<lib>@<entity>`, so two libraries
  can each declare an entity of one name: `entity lib.e` designates the one
  of `lib`, and `work` in a unit of `lib` designates `lib`.
* **`--std=<87|93|93c|00|02|08|19>`** (as in GHDL) is the standard the
  files are analyzed under, VHDL-2019 by default. Only the reserved words
  depend on it: a word a later standard reserves (`xnor` and `shared` since
  VHDL-93, `protected` since VHDL-2002, `context`, `force`, `release`,
  `default`, `parameter` since VHDL-2008, `private` and `view` since
  VHDL-2019) is a basic identifier under an earlier one, so that VHDL-93
  code can declare `signal context : bit;`.
* **Separate compilation.** `-sepcomp` records each VHDL file with its
  library and the `-vhdlcond` identifiers of the step, and `-link` analyzes
  them again into the same libraries and elaborates the whole design.
* **Library cells.** `-v cell.vhd` and `-y <dir> +libext+.vhd` (which reads
  `<dir>/<name>.vhd` when it declares entity `<name>`) supply entities that
  are bound where instantiated and are never implicit tops.

Every VHDL-specific command-line option, and the ones that do not apply to
VHDL, are listed in the README's *VHDL COMMAND LINE* section.
* **Conditional analysis** (LRM 24.2). `` `if `` / `` `elsif `` / `` `else ``
  / `` `end `` select the text analyzed; `` `warning "msg" `` and
  `` `error "msg" `` in that text report `PA0216` / `PA0217`, and an
  `` `error `` fails the analysis of its file. The standard identifiers are
  `VHDL_VERSION` = `"2019"`, `TOOL_TYPE` = `"SYNTHESIS"`, `TOOL_VENDOR` =
  `"chipsalliance"`, `TOOL_NAME` = `"Surelog"`, `TOOL_EDITION` = `""` and
  `TOOL_VERSION` = the `surelog --version` number. `-vhdlcond NAME=VALUE`
  (repeatable, the name in any case) defines one more or overrides a
  standard one: `-vhdlcond TOOL_TYPE=SIMULATION` reads the simulation
  branches.

## The IEEE library

The build compiles the IEEE packages once into
`<bin>/pkg/ieee/ieee.uhdm` (the `PrecompileIEEE` target, installed like the
precompiled UVM library). A design that says `use ieee.numeric_std.all;`
without supplying the package's source gets it from there, and only the
packages the design uses are written to its database.

* Included: `std_logic_1164`, `numeric_std`, `numeric_bit`,
  `numeric_std_unsigned`, `numeric_bit_unsigned`, `math_real`,
  `math_complex`, `std_logic_textio` (empty since VHDL-2008) (the IEEE
  open-source files, Apache-2.0, in `third_party/IEEE`).
* The Synopsys packages `std_logic_arith`, `std_logic_unsigned`,
  `std_logic_signed` and `std_logic_misc`, compiled into `ieee` as every
  tool does (`third_party/IEEE/synopsys`, redistributable under Synopsys's
  notice).  No option is needed, as in nvc; GHDL asks for `-fsynopsys`.
  Their operators are lowered to operations like the IEEE ones: under
  `use ieee.std_logic_signed.all` a `std_logic_vector` operand of `+`, `-`,
  `*`, `abs` or a relational operator is converted to `signed`, and
  `std_logic_arith`'s `SIGNED` / `UNSIGNED` are the predefined `signed` /
  `unsigned`.  Their functions (`conv_integer`, `ext`, `sxt`, ...) are
  bound to their bodies.
* Not included yet: `fixed_pkg`, `float_pkg` and `std.textio`.
* `std_ulogic`, `std_logic`, `std_logic_vector`, `signed` and `unsigned` are
  predefined logic types, with or without the cache.
* Sources given on the command line win over the precompiled package of the
  same library and name. `-noprecompiledcache` turns the cache off; calls to
  IEEE subprograms are then left unbound.

## How VHDL appears in UHDM

The complete mapping, with every class and property VHDL added to UHDM, is
UHDM's [docs/vhdl.md](https://github.com/chipsalliance/UHDM/blob/master/docs/vhdl.md).
The main shapes:

| VHDL | UHDM |
|---|---|
| entity + architecture | `module_inst` (`vpiArchitectureName`, `vpiLanguage` = VHDL) |
| generic | `parameter` + `param_assign` |
| port | `port` + `logic_net` |
| signal / variable / constant | `logic_net` / variable / `parameter` |
| package | `package` named `<library>@<name>` |
| function / procedure | `function` / `task`, overloads bound by signature |
| process | `always`, with the sensitivity list as its event control |
| concurrent / conditional assignment | `cont_assign`, with the delay of a single `after` |
| selected assignment; conditional assignment without a final else | `always_comb` |
| concurrent assignment of a waveform of several elements, `transport`, `reject`, or branches of different delays | its process (LRM 11.6), as `process (the signals it reads)`: an `always` of that event control, an `initial` when it reads none |
| `for` / `if` / `case` generate | `gen_scope_array` + `gen_scope`, elaborated per instance |
| component / entity instantiation | `module_inst` with `port` high connections |
| enumeration, record, array types | `enum_typespec`, `struct_typespec`, `array_typespec` / packed ranges |
| type conversion `unsigned(x)` | `vpiCastOp` operation |
| configuration declaration | resolved: each bound instance has the chosen entity and architecture; `vhpiCompInstKindP`, `vhpiCompNameP` keep how it was instantiated |
| block statement | `gen_scope_array` of one `gen_scope` |
| `use` clause | `import_typespec` on the unit (`lib.pkg`, item `all` or the name) |
| protected type | `class_defn`; a variable of it is a `class_var`, a method call a `method_task_call` / `method_func_call` |
| access / file type | `access_typespec` / `file_typespec`; `new` and `.all` are `vpiVhdlNewOp` / `vpiVhdlDerefOp` |
| physical type, `time` | `physical_typespec`, the units as `enum_const` |
| mode view (2019) | `mode_view` on the `port` |
| external name (2008) | `hier_path` with `vpiExternalName` |
| `force` / `release` | `force` / `release` |
| `and` / `or` / `not` / `xor` ... on `boolean` | logical operations (`vpiLogAndOp`, `vpiLogOrOp`, `vpiNotOp`, `vpiNeqOp`, `vpiEqOp`); on bits and vectors they are bitwise |
| waveform `a after t1, b after t2`, `reject` | `assignment` with `waveform_elems` and `reject_time` |
| loop label | the `vpiName` of the `for_stmt` / `while_stmt` / `forever_stmt` |
| range `l to r` / `l downto r` | `range`; `vhpiIsUpP` is true for `to` |

Two things a reader of the database should know:

* A clocked process keeps its VHDL shape: `process(clk) ... if
  rising_edge(clk)` is an `always @(clk)` whose body tests a call to
  `rising_edge`, not an `always @(posedge clk)`.
* A call to an IEEE subprogram is bound to the real body from the IEEE
  library (`ieee@numeric_std.resize`). A synthesis reader will usually want
  to recognize those by name rather than inline them.

## Mixed-language designs

A SystemVerilog module can instantiate a VHDL entity and a VHDL
architecture can instantiate a SystemVerilog module (or UDP), by name, with
generics / parameters and ports mapped by name or by position. The bound
instance appears in the elaborated tree under its parent like any other.

A VHDL design unit can also `use` a SystemVerilog package of the design
(`use work.pkg.all;`, as Questa's `-mixedsvvh` allows): its parameters,
types and subprograms are visible as those of a VHDL package.

## Supported

The lowering covers VHDL-2019 as the corpora below exercise it, including:

* configurations (component, entity and configuration instantiation, generic
  and port maps in a configuration, a configuration's own `use` clauses),
  `block` statements, for / if / case generate;
* generic packages and subprograms and their instantiation, so
  `fixed_pkg` / `float_pkg`; generic types; a generic package of a generic
  package (`generic map (<>)`);
* protected types, access types and allocators, file objects and
  `std.textio`; physical types and `time`;
* external names, `force` / `release` (including `force out`), mode views;
* embedded PSL (VHDL-2008): `assert always a -> next b;` is an
  `assert_stmt` over a `property_spec`;
* attribute names as a range or subtype (`x'range`, `x'subtype`), element
  constraints (`matrix(0 to 3)(7 downto 0)`, a record's
  `rec(x(1 to 3), p(1 to 4))`), individual association of a sliced, indexed
  or record-element formal, aliases of types and objects;
* simulation constructs: `wait`, `after` waveforms, `report`, assertions.
  `-synth` drops what a netlist cannot hold (time, file and access objects,
  shared variables, `wait for`) and keeps assertions.

## Not supported yet

* **Guarded signals.** A guarded assignment to a signal of kind `bus` or
  `register`, and the `disconnect` specification of such a signal, are
  reported as unsupported statements (`UH0701`). A guarded assignment to an
  ordinary signal is supported.
* **PSL in comments.** PSL written in `-- psl` comments is ignored as a
  comment; write it as VHDL-2008 embedded PSL instead.
* Lowering defects found by the test corpora are tracked as
  [issues titled `VHDL: ...`](https://github.com/chipsalliance/Surelog/issues?q=is%3Aissue+is%3Aopen+VHDL+in%3Atitle),
  for example #4605 (an unconstrained port takes its actual's subtype) and
  #4606 (`'instance_name` as a generic actual).

In the third-party corpora below, about 170 of their 11,400 VHDL files
still report a `UH07xx` error; some are tests written to be rejected (the
`non_compliant` directories, GHDL's error tests). Each test's reference log
lists them.

## Tests

* Unit tests: `src/DesignCompile/VhdlUhdmBuilder_test.cpp`.
* Regression designs: `tests/VhdlDesign`, `tests/VhdlMixed`,
  `tests/VhdlInstantiatesSv`, `tests/VhdlPackageSameNameCall`,
  `tests/RangeDirection`, and the other `tests/Vhdl*`.
* Third-party corpora under `third_party/tests`: `Neorv32` (a RISC-V SoC),
  `GhdlSynth`, `GhdlGna`, `GhdlVests`, `GhdlSanity`, `NvcRegress`,
  `NvcUnit`, `IeeeVhdlPackages`, `VhdlCompliance` (about 11,400 cases).
  Their reference logs record the errors still reported, so a fix shows up
  as a drop in a test's error count.
* `*Cob` variants of those corpora (`GhdlGnaCob`, `NvcRegressCob`, ...,
  about 5,100 cases, made by `scripts/gen_vhdl_cob.py`): each copies the
  top's constants and self-checks onto output ports, so a netlist keeps
  them. A self-check becomes a port `check_<n>`, TRUE when the check passes,
  and is proven by Yosys on GHDL's synthesis.
* End to end: [uhdm2rtlil](https://github.com/chipsalliance/uhdm2rtlil)
  reads every one of those cases into Yosys (`test/VHDL`) and proves its own
  VHDL tests against GHDL's synthesis.
