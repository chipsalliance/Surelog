// MixedLangCob vhdl_top_sv_cond_return: the SystemVerilog side, a module
// whose input width and multiplier are parameters.
module sv_mul #(parameter int W = 4, parameter int K = 1)
  (input  logic [W-1:0]  x,
   output logic [W+7:0]  y);
  assign y = x * K;
endmodule
