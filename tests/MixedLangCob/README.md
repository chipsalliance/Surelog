# MixedLangCob

Mixed SystemVerilog / VHDL designs. Each test is self-checking: its top has
`check_<n>` output ports that are true for every input value. Each test
covers one cross-language construct:

| test | top | what crosses the boundary |
|---|---|---|
| `sv_top_vhdl_generics` | SV | integer, boolean, string and std_logic_vector generics set from SV parameters |
| `vhdl_top_sv_params` | VHDL | int, bit, string and logic-vector SV parameters set from a VHDL component's generic map |
| `sv_top_vhdl_record_enum` | SV | a VHDL package's record and enumeration, imported in SV and used at a VHDL entity's ports |
| `sv_top_vhdl_unconstrained` | SV | unconstrained VHDL vector ports bound to two SV widths |
| `sv_gen_vhdl_instances` | SV | VHDL entities in SV for / if / case generates, generics from the genvar |
| `vhdl_gen_sv_instances` | VHDL | SV modules in VHDL for / if generates, by entity and by component |
| `vhdl_uses_sv_package` | SV | a VHDL entity using an SV package's parameter and function |
| `vhdl_library_sv_top` | SV | a VHDL entity analyzed into the library `alu_lib` (`--work=alu_lib`), instantiated as `entity alu_lib.alu` |
| `sv_top_vhdl_lib_map` | SV | the same with the library given by a library map (`-map lib.map`) |
| `sv_vhdl_sv_vhdl_chain` | SV | SV -> VHDL -> SV -> VHDL, a parameter passed through every crossing |
| `vhdl_top_sv_typed_ports` | VHDL | VHDL integer / bit actuals on SV 2-state `int` / `bit` / `byte` ports, SV default parameters (no generic map), a positional port map |
| `vhdl_top_sv_struct_port` | VHDL | an SV package's packed struct used for a VHDL signal bound to an SV struct port |
| `sv_top_vhdl_case_generate` | SV | natural / boolean generics selecting the arms of a VHDL case generate and an if / else generate |
| `vhdl_top_sv_paramod_reuse` | VHDL | one SV module under five parameter sets, two identical, one in a for generate |
| `sv_top_vhdl_two_libraries` | SV | two different entities named `core` in the libraries `liba` and `libb`, instantiated by qualified names |
| `sv_top_vhdl_scalar_types` | SV | VHDL boolean / natural / positive / bit / std_ulogic ports and an array-of-records output read through the imported package |
| `sv_top_vhdl_positional` | SV | positional parameter overrides and positional port connections of a VHDL entity |
| `vhdl_top_sv_vhdl_pkg_ports` | VHDL | a VHDL package's enumeration and record at an SV module's ports, imported in SV, with an enum coming back |
| `sv_top_vhdl_generic_type` | SV | a VHDL type generic (`generic (type t)`) set to two SV vector types |
| `sv_top_vhdl_mode_view` | SV | SV signals of a VHDL record type bound to VHDL-2019 mode-view ports (a view and its `'converse`) |
| `vhdl_top_sv_array_port` | VHDL | a VHDL `array (0 to 3)` of a byte subtype at an SV module's input port |
| `vhdl_top_sv_desc_array` | VHDL | a VHDL `array (3 downto 0)` at an SV module's input and output ports |
| `vhdl_top_sv_clog2_param` | VHDL | an SV parameter set from a VHDL for generate, the SV port width `$clog2` of it |
| `sv_top_vhdl_record_generic` | SV | a VHDL record generic set from SV assignment patterns, and left at its default |
| `sv_top_vhdl_nested_record` | SV | a VHDL package record nesting a record and an array, as packed structs at a VHDL entity's ports, nested fields read back in SV |
| `sv_vhdl_sv_gen_nested` | SV | generates nested both ways: SV generate -> VHDL for / if generate -> SV -> VHDL leaf, generics from each generate index |
| `vhdl_top_sv_signed_ports` | VHDL | numeric_std `signed` signals at an SV module's `logic signed` input and output ports |
| `sv_uses_vhdl_package_function` | SV | an SV top calling the functions of an imported VHDL package, its ports sized by the package's constant |
| `sv_top_vhdl_port_defaults` | SV | VHDL `in` ports with defaults left unconnected from SV (omitted, `.b()`), beside an implicit `.a` connection; generics defaulted or overridden |
| `sv_top_vhdl_clocked` | SV | a clocked VHDL entity (rising_edge process, synchronous reset, enable) at two widths, against an SV always_ff model, proven over cycles |
| `vhdl_top_sv_ascending_vector` | VHDL | ascending `std_logic_vector(0 to 7)` signals at an SV module's descending `logic [7:0]` ports, by component and by entity: `a(0)` is `a[7]` |
| `vhdl_top_sv_component_config` | VHDL | one VHDL component bound to two SV modules by configuration specifications (`for u_add : arith use entity work.sv_add generic map (...) port map (...)`, `for others`) that rename ports and map generics |
| `vhdl_top_sv_real_param` | VHDL | SV `real` parameters set from VHDL real generics (a literal, a real expression, the default) |
| `sv_top_vhdl_function_width` | SV | a VHDL entity's port sized by a VHDL package function of its generic (`log2ceil(N)`), at three generics, wired to SV `$clog2` widths |
| `sv_top_vhdl_expr_actuals` | SV | expressions at a VHDL entity's ports: a concatenation, a replication, part-selects, an xor, a reduction and a sized literal on the inputs; a part-select and a concatenation of part-selects as the output nets |
| `vhdl_top_sv_expr_actuals` | VHDL | expressions and pieces at an SV module's ports: an xor, a concatenation, a named-choice aggregate, a bit and a literal as actuals; an output associated in slices, into a slice, and open |
| `sv_top_vhdl_integer_range_ports` | SV | SV `int` signals at a VHDL entity's narrow integer-range ports (`integer range -8 to 7`, `natural range 0 to 15`, signed-range outputs) and an int parameter at an integer-range generic |
| `sv_top_vhdl_interface_refs` | SV | a VHDL-2019 entity whose interface lists refer to their own earlier declarations (`W2 := 2 * W`, `K : W'subtype`, `b : std_logic_vector(a'range)`, `c : a'subtype`), defaulted and overridden from SV |
| `sv_top_vhdl_generic_function` | SV | a VHDL entity with a generic function defaulted to a package function (`function f (...) return ... is rev`), left at its default from SV, beside a value generic set and defaulted |
| `sv_top_vhdl_enum_generic` | SV | a VHDL generic of an enumeration type from a VHDL package, set from SV to the imported enumeration's literals and left at its default |
| `sv_top_vhdl_view_array` | SV | an SV signal of a VHDL array-of-records type at a VHDL-2019 ARRAY mode-view port (`view (lane_master) of lane_arr`), each lane driven both ways |
| `sv_top_vhdl_cond_analysis` | SV | a VHDL-2019 entity whose generics, ports and architecture come from conditional-analysis branches (VHDL_VERSION, TOOL_TYPE), with trailing semicolons in its lists |
| `sv_top_vhdl_generic_package` | SV | a VHDL entity instantiating a generic package with its own generics (set from SV), beside a library-level instance of the package |
| `sv_top_vhdl_integer_vector` | SV | SV `int` unpacked arrays at a VHDL entity's INTEGER_VECTOR input and output ports |
| `sv_top_vhdl_element_ports` | SV | a VHDL-2019 entity whose ports take their subtypes from an earlier port (`i : in a'index`, `e : out a'element`, `b : out a'subtype`, `c : out std_logic_vector(a'reverse_range)`), the ascending one read bit by bit in SV |
| `sv_top_vhdl_view_buffer` | SV | an SV signal of a VHDL record type at a VHDL-2019 mode-view port whose view has BUFFER elements (`cnt, flag : buffer`), read back by the entity and by SV |
| `sv_top_vhdl_cond_actuals` | SV | a VHDL generic set from an SV parameter selecting, through VHDL-2019 conditional expressions, the actuals of a sub-entity's port map and a constant's value |
| `sv_top_vhdl_boolean_vector` | SV | SV `logic [0:3]` vectors at a VHDL entity's BOOLEAN_VECTOR(0 to 3) input and output ports |
| `sv_top_vhdl_wide_integer` | SV | an SV `longint` parameter beyond 32 bits at a VHDL integer generic, and a 40-bit SV vector at VHDL-2019 64-bit integer ports, the entity instantiated with the default and the SV value |
| `sv_top_vhdl_view_generate` | SV | a VHDL entity with a VHDL-2019 mode-view port (`view ch_v`) instantiated in an SV for generate, each port bound to an element of an SV unpacked array of the imported record, its generic set from the genvar |
| `sv_top_vhdl_view_slice` | SV | slices of an SV unpacked array of a VHDL record (`s[0:1]`, `s[2:4]`) at a VHDL array mode-view port of an unconstrained array type, the entity generating over `p'range` |
| `vhdl_top_sv_cond_generics` | VHDL | VHDL-2019 conditional expressions setting an SV module's parameters in a component's generic map (`W => 8 when WIDE else 4`, a three-way `K`) and selecting a port actual |
| `vhdl_top_sv_inferred_signal` | VHDL | VHDL signals of the unconstrained std_logic_vector taking their constraint from their initial value (VHDL-2019) at an SV module's ports, its width parameter set from their `'length` |
| `vhdl_top_sv_record_conv` | VHDL | VHDL-2019 conversions between a VHDL record and a closely related SV package struct (elements in another order) as the actual of an SV module's struct input and on the formal side of its struct output |
| `sv_top_vhdl_seqblock_clocked` | SV | a clock and a vector into a VHDL entity whose clocked process uses VHDL-2019 sequential blocks (block variables re-initialised every edge, a process variable kept across edges) |
| `vhdl_top_sv_cond_return` | VHDL | SV module parameters computed by VHDL functions with VHDL-2019 conditional returns (`return 8 when wide;`), directly in a component's generic map and through a constant, in a for generate |
| `sv_top_vhdl_integer64_ports` | SV | a 40-bit vector at a VHDL `integer range 0 to 2**40 - 1` port, a longint at a VHDL integer output, and 64-bit longint parameters (2**36, 2**37, -2**40) at a VHDL integer generic |
| `vhdl_top_sv_struct_individual` | VHDL | an SV module's packed-struct ports associated element by element (`i.hi => a, ..., o.f => g`) with plain VHDL signals, next to whole-record actuals |
| `sv_top_vhdl_gensub_generate` | SV | a VHDL entity, instantiated in an SV generate loop with the loop index as its generic, declaring a generic function instance (VHDL-2019 `parameter` keyword) per iteration of its own for generate |

nvc cannot simulate SystemVerilog. The oracle of each test is therefore
`golden.vhd`: the SystemVerilog side written in VHDL around the same VHDL
units (its `-- nvc:` line lists what to analyze; `--work=<lib>` analyzes the
files after it into `<lib>`). nvc (`--std=2019`) runs
`<test>_golden` with every check TRUE, under
`scripts/check_vhdl_cob_hand.py`. `golden.vhd` is not on the test's
command line.

Two tests are EXPECTED TO FAIL (see their headers):

| test | reason |
|---|---|
| `vhdl_top_sv_cond_return` | Surelog: a function with conditional returns folds wrong at elaboration (Surelog #4809), and a function call as an SV module's generic map actual is not folded (Surelog #4810) |
| `sv_top_vhdl_gensub_generate` | read_uhdm: an SV-instantiated VHDL entity's generate-local generic function instances all call iteration 0's (check_1, check_2; uhdm2rtlil #2401) |
