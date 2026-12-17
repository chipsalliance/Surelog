// MixedLangCob sv_vhdl_sv_vhdl_chain: SystemVerilog -> VHDL -> SystemVerilog
// -> VHDL, with a parameter passed through every crossing (K = 3 at the
// top, K and 2*K below).  Each check_<n> output is 1 for every input.
// Oracle: golden.vhd, the two SystemVerilog modules written in VHDL around
// the same VHDL units, run under nvc (--std=2019) with every check TRUE.
module sv_vhdl_sv_vhdl_chain (
  input  logic [7:0] d,
  output logic [7:0] r,
  output logic check_1);
  mid_vhd #(.K(3)) u (.p(d), .q(r));
  // leaf(x) = x + K; mid_sv(a) = leaf(a ^ 0f); u1 with K = 3, u2 with K = 6
  logic [7:0] s1;
  assign s1 = (d ^ 8'h0f) + 8'd3;
  assign check_1 = r == 8'((s1 ^ 8'h0f) + 8'd6);
endmodule
