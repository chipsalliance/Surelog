// MixedLangCob sv_top_vhdl_integer_vector: a SystemVerilog top binding
// unpacked arrays of SV `int` (`int v [0:2]`) to a VHDL entity's
// INTEGER_VECTOR(0 to 2) input and output ports: element i in SV is
// element i in VHDL, in both directions.  Each check_<n> output is 1 for
// every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist: the
// SV int array (3 x 32 bits) is resized to the VHDL integer_vector port
// (3 x 64 bits) as one vector, not element by element (uhdm2rtlil #2312).
module sv_top_vhdl_integer_vector
  (input  logic signed [7:0] a, b, c,
   output int sum,
   output logic check_1, check_2, check_3);
  int v [0:2];
  int r [0:2];
  assign v[0] = a;
  assign v[1] = b;
  assign v[2] = c;
  vsum u (.v(v), .sum(sum), .r(r));
  assign check_1 = (sum == a + b + c);
  assign check_2 = (r[0] == 2 * c) && (r[2] == 2 * a);
  assign check_3 = (r[1] == 2 * b);
endmodule
