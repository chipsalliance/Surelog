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

nvc cannot simulate SystemVerilog. The oracle of each test is therefore
`golden.vhd`: the SystemVerilog side written in VHDL around the same VHDL
units (its `-- nvc:` line lists what to analyze). nvc (`--std=2019`) runs
`<test>_golden` with every check TRUE, under
`scripts/check_vhdl_cob_hand.py`. `golden.vhd` is not on the test's
command line.

`sv_top_vhdl_generics` is EXPECTED TO FAIL on uhdm2rtlil's `read_uhdm`:
`S'length` of a string generic is not evaluated there (see its header).
