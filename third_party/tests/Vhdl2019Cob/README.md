# Vhdl2019Cob

Hand-written self-checking variants of the VHDL-2019 cases of
[NvcRegress](../NvcRegress) (`nvc/`, from nvc's regression tests and, for the VHDL-2019 cases of its
unit tests -- test/sem, test/parse, test/elab, test/simp, test/bounds,
test/lower --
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
| `nvc/view3`, `ghdl/issue3173`, `ghdl/issue3215` | read_uhdm: an unconstrained record element of a port |
| `nvc/issue856` | read_uhdm: `p(i).f(j).x` through an array-view block port |
| `nvc/func22` | read_uhdm: a constrained ascending function result evaluated at compile time is reversed (uhdm2rtlil #2277); a constant compared with an aggregate (uhdm2rtlil #2275) |
| `nvc/func23` | read_uhdm: bit writes to a field of a function-local record (uhdm2rtlil #2207) |
| `nvc/issue1388` | read_uhdm: a function-local ascending vector written through a stepped index |
| `nvc/gentype7` | read_uhdm: a block's generic-package array signal is driven against a constant (uhdm2rtlil #2188) |
| `nvc/conv9` | read_uhdm: a record conversion copies elements by position, not by name |
| `nvc/image2` | read_uhdm: `'image` of a non-static value, implicit `to_string` of a composite |
| `ghdl/issue3172` | read_uhdm: an unconstrained record element of a port |
| `ghdl/view01_top` | read_uhdm: array-view element writes are not rebased on the index range |
| `nvc/range4` | read_uhdm: a field of an element of a record-array function formal (uhdm2rtlil #2228) |
| `nvc/issue1274` | read_uhdm: a function building a local nested array (uhdm2rtlil #2205); a signal initialised from a slice of a constant (uhdm2rtlil #2193) |
| `nvc/issue1393` | read_uhdm: an empty record's signals become 1-bit wires |
| `nvc/issue1460` | read_uhdm: a compile-time call of a function returning an `(others => x)` aggregate evaluates to 0 (uhdm2rtlil #2269) |
| `nvc/attr18` | read_uhdm: `'image` of a non-static value (uhdm2rtlil #2190) |
| `nvc/seqblock2` | read_uhdm: a sequential block's constant from the loop parameter is not folded per iteration (uhdm2rtlil #2186) |
| `ghdl/issue3206` | read_uhdm: an unconstrained record element of a port |
| `nvc/gensub2`, `nvc/gensub3`, `nvc/gensub4` | read_uhdm: a generic subprogram instance called with constant arguments reads its value generics as 0 |
| `nvc/gensub5`, `nvc/issue924` | read_uhdm: `'image` is not evaluated; the implicit `to_string` of numeric_std `signed` is unbound |
| `nvc/gensub7` | read_uhdm: a local variable declared `init'subtype` of an unconstrained value generic gets no width (check_1, check_2) |
| `nvc/protected12` | read_uhdm refuses a protected-type variable inside a protected type (uhdm2rtlil #2200) |
| `ghdl/issue3020` | read_uhdm: a generic procedure instance does not call its box-defaulted generic function |
| `nvc/real5` | read_uhdm: array ordering operators compare the packed bits (uhdm2rtlil #2208) |
| `nvc/issue852` | read_uhdm: `'length` of a string formal at compile time (uhdm2rtlil #2278); an aggregate at compile time (uhdm2rtlil #2269) |
| `nvc/value4` | read_uhdm: a string literal of an array of a character enumeration is read as ASCII (uhdm2rtlil #2215) |
| `nvc/arith6` | read_uhdm: a variable's implicit initial value (`integer'left`) is not applied (uhdm2rtlil #2170) |
| `ghdl/issue3033` | read_uhdm: a string literal actual at compile time measures one character (uhdm2rtlil #2278); `'image` (uhdm2rtlil #2190) |
| `ghdl/issue3271` | read_uhdm: a `'Z'` driven onto a std_logic port is connected as a constant (uhdm2rtlil #2211) |
| `nvc/gtype1` | read_uhdm: a returned `element & array` loses its right operand (uhdm2rtlil #2279); `'length` of a call's result (uhdm2rtlil #2280) |
| `nvc/lcs2016_72b` | read_uhdm: a descending function result is reversed (uhdm2rtlil #2277); a constant compared with an aggregate (uhdm2rtlil #2275); `'length` of an unconstrained formal (uhdm2rtlil #2196) |
| `nvc/value3` | read_uhdm: a constant compared with an aggregate is false (uhdm2rtlil #2275) |
| `nvc/lcs2016_59` | read_uhdm: minimum / maximum of characters compare signed (uhdm2rtlil #2266); abs of a narrow integer-range value (uhdm2rtlil #2265) |
| `nvc/lcs2016_45a` | read_uhdm: writes to an array mode-view port's elements are not rebased on its index range (uhdm2rtlil #2184) |
| `nvc/cond2`, `nvc/issue760` | read_uhdm: attributes of an unconstrained formal -- a loop over its range that returns, a slice or aggregate actual (uhdm2rtlil #2196) |
| `nvc/initial` | read_uhdm aborts on an array signal with an initial value whose elements are all driven from one port (uhdm2rtlil #2267) |
