# Vhdl2019Cob

Hand-written self-checking variants of the VHDL-2019 cases of
[NvcRegress](../NvcRegress) (`nvc/`, from nvc's regression tests and, for the VHDL-2019 cases of its
unit tests -- test/sem, test/parse, test/elab, test/simp, test/bounds,
test/lower, test/driver, test/dump --
from those, GPL-3.0;
see `nvc/COPYING`) and of [GhdlGna](../GhdlGna) / [GhdlSynth](../GhdlSynth)
(`ghdl/`, from the GHDL testsuite, GPL-2.0; see `ghdl/COPYING.md`).
The cases in `lrm/` have no upstream test: each one is written from a
feature of IEEE Std 1076-2019 (the LRM clause or LCS its header names).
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
(uhdm2rtlil's `read_uhdm`) for inputs inside their declared ranges, and the
header gives the reason. `scripts/check_vhdl_cob_hand.py --prove` runs that
proof and reports every variant whose failing checks differ from its header:

| variant | reason |
|---|---|
| `nvc/issue970` | read_uhdm: compile-time `x(i)` of an integer-array formal reads bit i (check_1, uhdm2rtlil #2344); variables read but never written (check_3, uhdm2rtlil #2328) |
| `nvc/signal32` | read_uhdm: a returned aggregate for a record's unconstrained `integer_vector` element is packed at 32 bits per integer (uhdm2rtlil #2343) |
| `nvc/seqblock1` | read_uhdm: a block constant's initial value reads the block's later, hiding variable (check_1, uhdm2rtlil #2342) |
| `nvc/issue856` | read_uhdm: `p(i).f(j).x` through an array-view block port |
| `nvc/func23` | read_uhdm: element writes to an `integer_vector` field of a function-local record (uhdm2rtlil #2338) |
| `nvc/issue1388` | read_uhdm: a function-local ascending vector written through a stepped index |
| `nvc/gentype7` | read_uhdm: a block's signal is connected to another block's same-named package signal (uhdm2rtlil #2340) |
| `nvc/conv9` | read_uhdm: a record conversion copies elements by position, not by name |
| `nvc/image2` | read_uhdm refusal: `'image` of a non-static value, implicit `to_string` of a composite (uhdm2rtlil #2190) |
| `nvc/range4` | read_uhdm: an array of `T'range'value` records is packed with 32-bit fields (uhdm2rtlil #2341) |
| `nvc/issue1274` | read_uhdm refusal: `arr12(..)(..)`, an element of an element of an array of arrays (uhdm2rtlil #2320) |
| `nvc/attr18` | read_uhdm refusal: `'image` of a non-static value (uhdm2rtlil #2190) |
| `nvc/gensub5` | read_uhdm: `'image` is not evaluated; the implicit `to_string` of numeric_std `signed` is unbound |
| `nvc/issue924` | read_uhdm refusal: the implicit `to_string` of a run-time numeric_std `signed` value (uhdm2rtlil #2190) |
| `nvc/gensub7` | read_uhdm: an unconstrained value generic of a generic function is read with no width (check_1, check_2; uhdm2rtlil #2339) |
| `nvc/protected12` | read_uhdm: a method call whose prefix is a hier_path (`sv.inc1`, a call of `sv.c1.increment` through an alias) is not imported (uhdm2rtlil #2348) |
| `nvc/value4` | read_uhdm: a string literal of an array of a character enumeration is read as ASCII (check_1; uhdm2rtlil #2215) |
| `nvc/arith6` | read_uhdm: a variable read but never written does not take its implicit initial value (`integer'left`) (check_1; uhdm2rtlil #2328) |
| `ghdl/issue3271` | read_uhdm: a `'Z'` driven onto a std_logic port is connected as a constant (uhdm2rtlil #2211) |
| `nvc/gtype1` | read_uhdm: with a run-time actual, `element & call` in a conditional return loses its right operand, and `'length` of a call returning a conditional expression is not evaluated (check_2, check_3; uhdm2rtlil #2333, after #2279 / #2280) |
| `nvc/lcs2016_72b` | read_uhdm: `'length` of an unconstrained formal (check_4; uhdm2rtlil #2196) |
| `nvc/cond2` | read_uhdm: the attributes of a slice actual of an unconstrained formal (check_3; uhdm2rtlil #2196) |
| `nvc/reflect6` | read_uhdm: an element select by a signed index into a `-1 to 1` array misses the negative index (check_4; uhdm2rtlil #2283) |
| `nvc/initial` | read_uhdm: a process variable whose elements are not all written does not take its initial value (check_3; uhdm2rtlil #2328) |
| `nvc/vhdl4` | read_uhdm: a generic of a constrained array subtype whose actual is a constant's name is read with its elements reversed (check_1; uhdm2rtlil #2337) |
| `nvc/record40` | read_uhdm: a record element initialised from a folded call holds its elements reversed (check_1, check_2; uhdm2rtlil #2334); a variable never written loses its initial value (check_4; uhdm2rtlil #2328) |
| `lrm/lrm_cond_actuals` | read_uhdm: `a + b + 1` in the else arm of a conditional expression is zero-extended (check_3; uhdm2rtlil #2329) |
| `lrm/lrm_cond_inits` | read_uhdm: a process variable never written does not take its conditional initial value (check_1; uhdm2rtlil #2328) |
| `lrm/lrm_gensub_local` | read_uhdm: `return f(...)` of a function that returns from an if / else reads 0 (check_3; uhdm2rtlil #2330) |
| `lrm/lrm_iface_element` | read_uhdm: a record aggregate port actual is packed at its actuals' widths (check_3, check_4; uhdm2rtlil #2331) |
| `lrm/lrm_seqblock_subprog` | read_uhdm: a sequential-block variable in a function does not take its initial value (check_1; uhdm2rtlil #2328); a function loop bounded by its formal is dropped (check_3; uhdm2rtlil #2332) |
