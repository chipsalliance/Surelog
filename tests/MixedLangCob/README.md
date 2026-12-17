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

nvc cannot simulate SystemVerilog. The oracle of each test is therefore
`golden.vhd`: the SystemVerilog side written in VHDL around the same VHDL
units (its `-- nvc:` line lists what to analyze; `--work=<lib>` analyzes the
files after it into `<lib>`). nvc (`--std=2019`) runs
`<test>_golden` with every check TRUE, under
`scripts/check_vhdl_cob_hand.py`. `golden.vhd` is not on the test's
command line.

Four tests are EXPECTED TO FAIL (see their headers):

| test | reason |
|---|---|
| `sv_top_vhdl_generics` | uhdm2rtlil's `read_uhdm`: `S'length` of a string generic is not evaluated |
| `vhdl_top_sv_struct_port` | Surelog #4629: a VHDL signal typed by an SV package typedef is UH0705 |
| `sv_top_vhdl_positional` | Surelog #4639: positional ports fail (UH0701) when every generic is overridden |
| `sv_top_vhdl_scalar_types` | read_uhdm: the ascending array of records crosses the port in opposite element order |
