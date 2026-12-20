// MixedLangCob vhdl_top_sv_inferred_signal: a SystemVerilog module whose
// port width W is a parameter: it reverses its input and reports W.
module sv_mix #(parameter int W = 4) (
  input  logic [W-1:0] a,
  input  logic [W-1:0] b,
  output logic [W-1:0] y,
  output logic [7:0]   w_o);
  always_comb
    for (int i = 0; i < W; i++)
      y[i] = a[W-1-i] ^ b[i];
  assign w_o = 8'(W);
endmodule
