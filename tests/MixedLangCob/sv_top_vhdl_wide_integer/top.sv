// MixedLangCob sv_top_vhdl_wide_integer: a SystemVerilog top setting a
// VHDL integer generic from an SV `longint` parameter beyond 32 bits
// (2**37) and binding a 40-bit SV vector to the VHDL-2019 64-bit integer
// ports of the entity (`integer range 0 to 2**40 - 1`, `integer`).  Each
// check_<n> output is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: check_2 is not proven on read_uhdm's netlist: the
// $paramod key truncates the generic to 32 bits, so u1 (G = 2**37) reuses
// u0's module (G = 2**36) (uhdm2rtlil #2336).
module sv_top_vhdl_wide_integer
  #(parameter longint G1 = 64'd137438953472)  // 2**37
  (input  logic [39:0] x,
   output longint      s0_o,
   output logic        check_1, check_2, check_3);
  longint s0, s1;
  logic [7:0] h0, h1;
  wide u0 (.x(x), .s(s0), .hi(h0));
  wide #(.G(G1)) u1 (.x(x), .s(s1), .hi(h1));
  assign s0_o = s0;
  assign check_1 = (s0 == longint'(x) + 64'd68719476736);   // + 2**36
  assign check_2 = (s1 == longint'(x) + G1);
  assign check_3 = (h0 == x[39:32]) && (h1 == h0);
endmodule
