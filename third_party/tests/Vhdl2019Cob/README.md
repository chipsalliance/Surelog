# Vhdl2019Cob

Hand-written self-checking variants of the VHDL-2019 cases of
[NvcRegress](../NvcRegress) (`nvc/`, from nvc's regression tests and, for the VHDL-2019 cases of its
unit tests -- test/sem, test/parse, test/elab, test/simp, test/bounds --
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
(uhdm2rtlil's `read_uhdm`), and the header gives the reason:

| variant | reason |
|---|---|
| `nvc/issue970` | read_uhdm: `idx'pred` / `idx'succ` with a variable argument (uhdm2rtlil #2185) |
| `nvc/signal32` | read_uhdm: a record aggregate in a constant-folded function evaluates to 0 (uhdm2rtlil #2206) |
| `nvc/seqblock1` | read_uhdm: a block constant initialised from a process variable reads X (uhdm2rtlil #2186) |
| `nvc/view3`, `ghdl/issue3173`, `ghdl/issue3215` | read_uhdm: an unconstrained record element of a port |
| `nvc/issue856` | read_uhdm: `p(i).f(j).x` through an array-view block port |
| `nvc/func22` | read_uhdm: a function returning a local `integer_vector` reads as zeros (uhdm2rtlil #2205) |
| `nvc/func23` | read_uhdm: bit writes to a field of a function-local record (uhdm2rtlil #2207) |
| `nvc/issue932` | read_uhdm: `'length` of an unconstrained formal (uhdm2rtlil #2196) |
| `nvc/issue1388` | read_uhdm: a function-local ascending vector written through a stepped index |
| `nvc/gentype7` | read_uhdm: `bit_vector(s)` keeps one bit; a block's generic-package array signal |
| `nvc/conv9` | read_uhdm: a record conversion copies elements by position, not by name |
| `nvc/image2` | read_uhdm: `'image` of a non-static value, implicit `to_string` of a composite |
| `ghdl/issue3172` | read_uhdm: an unconstrained record element of a port |
| `ghdl/view01_top` | read_uhdm: array-view element writes are not rebased on the index range |
| `nvc/reflect6` | Surelog #4636 (`'reflect` of a type is dropped under `-synth`) |
| `nvc/range4` | Surelog #4637 (`T'range'value` is not folded) |
| `nvc/issue1274` | read_uhdm: a function building a local nested array (uhdm2rtlil #2205); a signal initialised from a slice of a constant (uhdm2rtlil #2193) |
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
| `nvc/real5` | read_uhdm: array ordering operators compare the packed bits (uhdm2rtlil #2208); `maximum` / `minimum` of an array are unbound (uhdm2rtlil #2209) |
| `nvc/issue852` | Surelog #4667 (a record signal initialised by a function returning a constrained local variable stays unconstrained); read_uhdm: a record signal loses its initial value once an element is written (uhdm2rtlil #2210) |
| `nvc/value4` | read_uhdm: a string literal of an array of a character enumeration is read as ASCII (uhdm2rtlil #2215) |
| `nvc/arith6` | read_uhdm: a variable's implicit initial value (`integer'left`) is not applied (uhdm2rtlil #2170) |
| `ghdl/issue3033` | Surelog #4665 (a physical literal keeps its abstract literal); read_uhdm: a loop over `'range` of an unconstrained formal does not run (uhdm2rtlil #2213), `'image` (uhdm2rtlil #2190) |
| `ghdl/issue3223` | read_uhdm: an unconstrained array view port measures one element (uhdm2rtlil #2212) |
| `ghdl/issue3271` | read_uhdm: a `'Z'` driven onto a std_logic port is connected as a constant (uhdm2rtlil #2211) |
| `ghdl/issue3464` | Surelog #4664 (a case generate over character-literal choices is UH0701) |
| `nvc/condexpr` | Surelog #4674 (`return e when c else unaffected` becomes a two-operand conditional); read_uhdm: a procedure's second conditional return is not taken (uhdm2rtlil #2220) |
| `nvc/gtype1` | Surelog #4676 (`A'index'low` of a generic array type is not folded) |
| `nvc/issue1017`, `nvc/issue1201` | read_uhdm: an ascending array port reads its actual reversed (a top-level port, an association in pieces; uhdm2rtlil #2221) |
| `nvc/issue1607` | Surelog #4677 (a conditional expression as a generic map actual is a syntax error) |
| `nvc/lcs2016_07` | read_uhdm: a sequential-block variable that hides a process variable (uhdm2rtlil #2216), and its initial value on each entry (uhdm2rtlil #2217) |
| `nvc/lcs2016_18` | Surelog #4675 (`v'index(1)` of an object folds to the type's index subtype), #4676 (`T'index'low` is not folded) |
| `nvc/lcs2016_19` | read_uhdm: a bit_vector signal's initial value (uhdm2rtlil #2218); an integer_vector element compared with a narrow port (uhdm2rtlil #2219); #2191 |
| `nvc/lcs2016_49` | Surelog #4678 (`parameter map` is a syntax error; a generic procedure called with an inline generic map is unbound) |
| `nvc/lcs2016_72b` | read_uhdm: a function returning a local integer_vector (uhdm2rtlil #2205); `'length` of an unconstrained formal (uhdm2rtlil #2196) |
| `nvc/lcs2016_i03` | Surelog #4679 (a signature on a generic map formal is a syntax error) |
| `ghdl/issue3203` | read_uhdm: an unconstrained array view port measures one element (uhdm2rtlil #2212) |
| `ghdl/issue3447` | Surelog #4665 (a physical literal keeps its abstract literal) |
