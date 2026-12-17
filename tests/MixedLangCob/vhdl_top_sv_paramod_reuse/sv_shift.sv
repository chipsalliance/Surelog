// MixedLangCob vhdl_top_sv_paramod_reuse: one SystemVerilog module with a
// width and a shift-amount parameter, and a localparam derived from both.
module sv_shift #(parameter int W = 8, parameter int SH = 1) (
  input  logic [W-1:0] d,
  output logic [W-1:0] rl,
  output logic [W-1:0] sr);
  localparam int K = SH % W;
  assign rl = (d << K) | (d >> (W - K));
  assign sr = d >> K;
endmodule
