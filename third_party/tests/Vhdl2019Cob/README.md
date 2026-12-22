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
| `nvc/signal32` | read_uhdm: a returned aggregate for a record's unconstrained `integer_vector` element is packed at 32 bits per integer (uhdm2rtlil #2343) |
| `nvc/issue856` | read_uhdm: `p(i).f(j).x` through an array-view block port (uhdm2rtlil #2180) |
| `nvc/issue1388` | Surelog: `idx'length` of a subtype `x'index` (x an unconstrained formal) is folded to 0, so the generic reverse returns its argument (check_1, check_2, check_4; Surelog #4807) |
| `nvc/conv9` | read_uhdm: a nested record element is converted by position, not by name, and a conversion to a record with an unconstrained element is wrong (check_2 to check_4; uhdm2rtlil #2357) |
| `nvc/image2` | read_uhdm refusal: `'image` of a non-static value, implicit `to_string` of a composite (uhdm2rtlil #2190) |
| `nvc/range4` | read_uhdm: an array of `T'range'value` records is packed with 32-bit fields (uhdm2rtlil #2341) |
| `nvc/issue1274` | read_uhdm refusal: `r(k)(m) := ...`, a write to an element of an element of a local array of integer arrays in a function evaluated at compile time (uhdm2rtlil #2320) |
| `nvc/attr18` | read_uhdm refusal: `'image` of a non-static value (uhdm2rtlil #2190) |
| `nvc/gensub5` | read_uhdm: `'length` of a call returning `'image` of a run-time enumeration value is an empty operand (check_3; uhdm2rtlil #2393) |
| `nvc/issue924` | read_uhdm refusal: the implicit `to_string` of a run-time numeric_std `signed` value (uhdm2rtlil #2190) |
| `nvc/gensub7` | read_uhdm: the numeric_bit instance's function-local `rv` (an array_var of bit) is never assigned (check_2; uhdm2rtlil #2379) |
| `nvc/value4` | read_uhdm: a string literal of an array of a character enumeration is read as ASCII (check_1; uhdm2rtlil #2215) |
| `nvc/arith6` | Surelog: the predefined `integer` int_typespec has no range, so a variable read but never written loses its implicit initial value `integer'low` (check_1; Surelog #4806) |
| `ghdl/issue3271` | read_uhdm: a `'Z'` driven onto a std_logic port is connected as a constant (uhdm2rtlil #2211) |
| `nvc/lcs2016_72b` | read_uhdm: `'length` of an unconstrained formal (check_4; uhdm2rtlil #2196) |
| `nvc/cond2` | read_uhdm: the attributes of a slice actual of an unconstrained formal (check_3; uhdm2rtlil #2196) |
| `nvc/reflect6` | read_uhdm: an element select by a signed index into a `-1 to 1` array misses the negative index (check_4; uhdm2rtlil #2283) |
| `nvc/initial` | read_uhdm: a process variable whose elements are not all written loses its initial value for the others (check_3; uhdm2rtlil #2361) |
| `lrm/lrm_empty_record` | read_uhdm: a signed record field passed as a function's integer actual is zero-extended (check_3; uhdm2rtlil #2356) |
| `lrm/lrm_inferred_constraints` | read_uhdm: a process variable loses its initial value for the elements the process does not write (check_4; uhdm2rtlil #2361) |
| `lrm/lrm_genpkg_subprog` | read_uhdm: a compile-time call of a generic function with an interface-package generic loses the package's function and constant (check_4; uhdm2rtlil #2395) |
| `lrm/lrm_integer64` | read_uhdm: a non-negative integer-range port wider than 32 bits is sign-extended (check_1, check_2; uhdm2rtlil #2396) |
| `lrm/lrm_private_eq_generic` | Surelog: `v(i) = k` on an element of a generic array type stays the predefined equality instead of the user `"="` the box default names (check_3, check_4; Surelog #4808) |
| `lrm/lrm_view_individual_assoc` | read_uhdm: a view port associated element by element with plain signals drives its in elements back (check_1; uhdm2rtlil #2397) |
| `lrm/lrm_view_procedure_param` | read_uhdm: `q(i).op` on an array-of-records signal parameter of a procedure is not resolved (check_4; uhdm2rtlil #2398) |
| `lrm/lrm_array_discrete_index` | read_uhdm: a loop body `k := k + 1; s := s + k * ...` reads a stale k (check_1, check_2, check_4; uhdm2rtlil #2399) |
| `lrm/lrm_element_class_generic` | read_uhdm refusal: a loop over `x'range` whose actual is another call's result (uhdm2rtlil #2400, #2332) |
