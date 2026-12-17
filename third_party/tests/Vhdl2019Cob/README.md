# Vhdl2019Cob

Hand-written self-checking variants of the VHDL-2019 cases of
[NvcRegress](../NvcRegress) (`nvc/`, from nvc's regression tests, GPL-3.0;
see `nvc/COPYING`) and of [GhdlGna](../GhdlGna) / [GhdlSynth](../GhdlSynth)
(`ghdl/`, from the GHDL testsuite, GPL-2.0; see `ghdl/COPYING.md`).
`scripts/gen_vhdl_cob.py` writes the other `*Cob` suites; it cannot rewrite these cases.
Most of them are testbenches around mode views, sequential blocks,
conditional analysis or generic subprograms, with `wait for` stimulus. So
each one is rewritten by hand, and the header of each variant names its
upstream case and the VHDL-2019 feature it exercises.

In every variant:

* the top entity has the upstream case's name;
* what the test drove is an `in` port, and what it observed is an `out` port;
* each upstream assertion is a `check_<n> : out boolean` port that is TRUE for
  every value of the `in` ports. Where a check generalizes an assertion
  over the inputs, the upstream values are kept as one more check.

The gate is nvc (`--std=2019`): `scripts/check_vhdl_cob_hand.py` runs each top
for 1 ns with every check TRUE, then runs its testbench `tb/<top>_tb.vhd[l]`,
which drives the `in` ports with several values and asserts the checks. The
testbenches are not in `batch.txt`.

A variant whose header says `EXPECTED TO FAIL` is legal and passes the nvc
gate. Its checks are not proven on a synthesis reader's netlist
(uhdm2rtlil's `read_uhdm`), and the header gives the reason:

| variant | reason |
|---|---|
| `nvc/issue970` | read_uhdm: `idx'pred` / `idx'succ` with a variable argument (uhdm2rtlil #2185) |
| `nvc/signal32` | read_uhdm: a record aggregate in a constant-folded function evaluates to 0 (uhdm2rtlil #2206) |
| `nvc/seqblock1` | read_uhdm: a block constant initialised from a process variable reads X (uhdm2rtlil #2186) |
| `nvc/issue815` | Surelog #4654 (`'value` of a bit-string literal is not folded) |
| `nvc/view3`, `ghdl/issue3173`, `ghdl/issue3215` | read_uhdm: an unconstrained record element of a port |
| `nvc/issue856` | read_uhdm: `p(i).f(j).x` through an array-view block port |
| `nvc/func22` | read_uhdm: a function returning a local `integer_vector` reads as zeros (uhdm2rtlil #2205); Surelog #4655 (a constant initializer gets no sized copy) |
| `nvc/func23` | Surelog #4655 (a record-typed return identifier gets no sized copy) |
| `nvc/issue932` | read_uhdm: `'length` of an unconstrained formal (uhdm2rtlil #2196) |
| `nvc/value2` | Surelog #4654 (`'value` of a composite type is not folded) |
| `nvc/issue1388` | read_uhdm: a function-local ascending vector written through a stepped index |
| `nvc/gentype7` | read_uhdm: `bit_vector(s)` keeps one bit; a block's generic-package array signal |
| `nvc/conv9` | read_uhdm: a record conversion copies elements by position, not by name |
| `nvc/issue1366` | read_uhdm: `'length` of an unconstrained record element of an array |
| `nvc/image2` | read_uhdm: `'image` of a non-static value, implicit `to_string` of a composite |
| `ghdl/issue3172` | read_uhdm: an unconstrained record element of a port |
| `ghdl/view01_top` | read_uhdm: array-view element writes are not rebased on the index range |
| `nvc/reflect6` | Surelog #4636 (`'reflect` of a type is dropped under `-synth`) |
| `nvc/range4` | Surelog #4637 (`T'range'value` is not folded) |
| `nvc/issue1274` | read_uhdm: a signal initialised from a slice of a constant (uhdm2rtlil #2193); Surelog #4656 (an `(open)` index range is not taken from the initial value) |
| `nvc/issue1393` | read_uhdm: an empty record's signals become 1-bit wires |
| `nvc/cond5`, `nvc/view6`, `nvc/issue1460` | read_uhdm: aggregate elements from a narrow integer-range value are not extended to the element width |
| `nvc/attr18` | read_uhdm: `'image` of a non-static value; `x'leftof(n)` of a narrow integer-range port loses its sign |
| `nvc/cover16` | read_uhdm: the scalar of `b and d` (std_logic and std_logic_vector) is zero-extended |
| `nvc/integer2` | read_uhdm: `'length` of an unconstrained formal; an element at an index near `integer'left` |
| `nvc/seqblock2` | read_uhdm: a sequential block's constant from the loop parameter is not folded per iteration |
| `ghdl/issue3206` | read_uhdm: an unconstrained record element of a port |
| `nvc/gensub2`, `nvc/gensub3`, `nvc/gensub4` | read_uhdm: a generic subprogram instance called with constant arguments reads its value generics as 0 |
| `nvc/gensub5`, `nvc/issue924` | read_uhdm: `'image` is not evaluated; the implicit `to_string` of numeric_std `signed` is unbound |
| `nvc/gensub7` | read_uhdm: a local variable declared `x'subtype` of an unconstrained formal gets no width |
| `nvc/protected12` | Surelog #4647 (`-synth` drops a protected body's protected variables as shared); read_uhdm refuses a protected variable inside a protected type |
| `ghdl/issue3020` | read_uhdm: a generic procedure instance does not call its box-defaulted generic function |
