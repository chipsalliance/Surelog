// MixedLangCob sv_top_vhdl_integer_range_ports: a SystemVerilog top
// connecting SV `int` signals to a VHDL entity's ports of NARROW INTEGER
// RANGE subtypes (`integer range -8 to 7`, `natural range 0 to 15`, and
// outputs of signed ranges), and an int parameter to an integer-range
// generic, at the default and at a negative value.  The SV inputs are
// a 4-bit signed and a 4-bit unsigned value widened to int.  Each check_<n>
// output is 1 for every input value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: check_1, check_2 and check_4 are not proven on
// read_uhdm's netlist: the VHDL entity's sums and differences of its
// narrow integer-range ports are taken at the ports' width and
// signedness (uhdm2rtlil #2265).
module sv_top_vhdl_integer_range_ports
  (input  logic signed [3:0] sa,
   input  logic [3:0] ub,
   output int s1_o,
   output logic check_1, check_2, check_3, check_4);
  int a, b, s1, d1, m1, s2, d2, m2;
  assign a = sa;
  assign b = ub;
  rng u1 (.a(a), .b(b), .s(s1), .d(d1), .m(m1));
  rng #(.K(-4)) u2 (.a(a), .b(b), .s(s2), .d(d2), .m(m2));
  assign s1_o = s1;
  assign check_1 = (s1 == a + b + 1) && (s2 == a + b - 4);
  assign check_2 = (d1 == a - b) && (d2 == d1);
  assign check_3 = (m1 == (a < 0 ? -a : a)) && (m2 == m1);
  assign check_4 = (s1 < 0) == (a + b + 1 < 0);
endmodule
