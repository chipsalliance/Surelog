// MixedLangCob sv_vhdl_sv_vhdl_chain: a SystemVerilog module between two
// VHDL entities; it passes its own parameter down as the leaf's generic.
module mid_sv #(parameter int K = 1) (
  input  logic [7:0] a,
  output logic [7:0] b);
  logic [7:0] t;
  leaf #(.K(K)) u_leaf (.x(a ^ 8'h0f), .y(t));
  assign b = t;
endmodule
