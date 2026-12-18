// MixedLangCob sv_top_vhdl_generic_function: a SystemVerilog top
// instantiating a VHDL entity that has a GENERIC FUNCTION (`function f
// (x : std_logic_vector) return std_logic_vector is rev`), left at its
// default from SV -- SV cannot set a subprogram generic -- beside the
// value generic N overridden and defaulted.  f, the package's bit
// reversal, is applied at three widths.  Each check_<n> output is 1 for
// every input value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_generic_function
  (input  logic [7:0] x,
   output logic [7:0] y8,
   output logic check_1, check_2, check_3);
  logic [3:0] y4;
  logic [2:0] y3;
  xform u8 (.a(x), .y(y8));
  xform #(.N(4)) u4 (.a(x[7:4]), .y(y4));
  xform #(.N(3)) u3 (.a(x[2:0]), .y(y3));
  assign check_1 = (y8 == {<<{x}});
  assign check_2 = (y4 == {x[4], x[5], x[6], x[7]});
  assign check_3 = (y3 == {x[0], x[1], x[2]});
endmodule
