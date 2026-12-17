// MixedLangCob sv_uses_vhdl_package_function: a SystemVerilog top that
// imports a VHDL package and calls its FUNCTIONS (and sizes its ports
// with its constant): SV -> VHDL subprogram calls, the reverse of
// vhdl_uses_sv_package.  Each check_<n> output is 1 for every input
// value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: Surelog leaves the SV calls of the VHDL package's
// functions unbound (Surelog #4666), so read_uhdm finds no definition.
module sv_uses_vhdl_package_function
  import util_pkg::*;
  (input  logic [W-1:0] d,
   output logic [W-1:0] r,
   output logic check_1, check_2);
  assign r = rev(d);
  assign check_1 = (r[0] == d[W-1]) && (r[W-1] == d[0]) && (rev(r) == d);
  assign check_2 = (ones(d) == $countones(d)) && (ones(~d) == W - $countones(d));
endmodule
