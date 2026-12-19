# Vhdl2019Cob

Hand-written self-checking variants of the VHDL-2019 cases of
[NvcRegress](../NvcRegress) (`nvc/`, from nvc's regression tests and, for the VHDL-2019 cases of its
unit tests -- test/sem, test/parse, test/elab, test/simp, test/bounds,
test/lower, test/driver, test/dump --
from those, GPL-3.0;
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
(uhdm2rtlil's `read_uhdm`) for inputs inside their declared ranges, and the
header gives the reason. `scripts/check_vhdl_cob_hand.py --prove` runs that
proof and reports every variant whose failing checks differ from its header:

| variant | reason |
|---|---|
| `nvc/issue970` | read_uhdm: aggregate values in a call evaluated at compile time (uhdm2rtlil #2269) |
| `nvc/signal32` | read_uhdm: a record aggregate in a constant-folded function evaluates to 0 (uhdm2rtlil #2206) |
| `nvc/seqblock1` | read_uhdm: a block constant initialised from a process variable reads X (uhdm2rtlil #2186) |
| `ghdl/issue3215` | Surelog: a record port with an unconstrained element keeps the unconstrained type when its actual is an element of an array signal, `c(0)` (check_2; Surelog #4734) |
| `nvc/issue856` | read_uhdm: `p(i).f(j).x` through an array-view block port |
| `nvc/func23` | read_uhdm: bit writes to a field of a function-local record (uhdm2rtlil #2207) |
| `nvc/issue1388` | read_uhdm: a function-local ascending vector written through a stepped index |
| `nvc/gentype7` | read_uhdm: a block's generic-package array signal is driven against a constant (uhdm2rtlil #2188) |
| `nvc/conv9` | read_uhdm: a record conversion copies elements by position, not by name |
| `nvc/image2` | read_uhdm refusal: `'image` of a non-static value, implicit `to_string` of a composite (uhdm2rtlil #2190) |
| `nvc/range4` | read_uhdm: a field of an element of a record-array function formal (uhdm2rtlil #2228) |
| `nvc/issue1274` | read_uhdm: a function building a local nested array (uhdm2rtlil #2205); a signal initialised from a slice of a constant (uhdm2rtlil #2193) |
| `nvc/attr18` | read_uhdm refusal: `'image` of a non-static value (uhdm2rtlil #2190) |
| `nvc/gensub5` | read_uhdm: `'image` is not evaluated; the implicit `to_string` of numeric_std `signed` is unbound |
| `nvc/issue924` | read_uhdm refusal: the implicit `to_string` of a run-time numeric_std `signed` value (uhdm2rtlil #2190) |
| `nvc/gensub7` | read_uhdm: a local variable declared `init'subtype` of an unconstrained value generic gets no width (check_1, check_2) |
| `nvc/protected12` | read_uhdm refuses a protected-type variable inside a protected type (uhdm2rtlil #2200) |
| `nvc/issue852` | read_uhdm: `'length` of a string formal at compile time (uhdm2rtlil #2278); an aggregate at compile time (uhdm2rtlil #2269) |
| `nvc/value4` | read_uhdm: a string literal of an array of a character enumeration is read as ASCII (check_1; uhdm2rtlil #2215) |
| `nvc/arith6` | read_uhdm: a variable's implicit initial value (`integer'left`) is not applied (uhdm2rtlil #2170) |
| `ghdl/issue3033` | read_uhdm: a string literal actual at compile time measures one character (uhdm2rtlil #2278); `'image` (uhdm2rtlil #2190) |
| `ghdl/issue3271` | read_uhdm: a `'Z'` driven onto a std_logic port is connected as a constant (uhdm2rtlil #2211) |
| `nvc/gtype1` | read_uhdm: a returned `element & array` loses its right operand (uhdm2rtlil #2279); `'length` of a call's result (uhdm2rtlil #2280) |
| `nvc/lcs2016_72b` | read_uhdm: `'length` of an unconstrained formal (check_4; uhdm2rtlil #2196) |
| `nvc/cond2` | read_uhdm: the attributes of a slice actual of an unconstrained formal (check_3; uhdm2rtlil #2196) |
| `nvc/reflect6` | read_uhdm: an element select by a signed index into a `-1 to 1` array misses the negative index (check_4; uhdm2rtlil #2283) |
| `nvc/initial` | read_uhdm aborts on an array signal with an initial value whose elements are all driven from one port (uhdm2rtlil #2267) |
| `nvc/vhdl4` | read_uhdm: an entity with an unconstrained-array generic is imported from its definition, `C'length` unfolded (check_4; uhdm2rtlil #2310) |
| `nvc/interface` | read_uhdm: an element select of a record's string element reads 0 (check_2, check_4; uhdm2rtlil #2311) |
| `nvc/length` | Surelog: `'length` of an enumeration subtype is its base type's; `character'length` is not folded (check_2; Surelog #4735) |
| `nvc/lcs2016_99` | Surelog: `'range'value` is not folded (check_1, check_3 to check_5; Surelog #4736) |
| `nvc/issue1424` | Surelog: `to_string` of a composite constant is not folded (Surelog #4737) |
| `nvc/attr20` | Surelog: `'path_name` of a package and of its constant (check_3; Surelog #4738) |
| `nvc/vhdl2019b` | Surelog: the STD.ENV tool-information functions are unbound (check_4; Surelog #4739) |
