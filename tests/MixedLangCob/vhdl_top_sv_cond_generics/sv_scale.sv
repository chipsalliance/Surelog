// MixedLangCob vhdl_top_sv_cond_generics: a SystemVerilog module whose int
// parameters (W, the port width, and K, an addend) are set from a VHDL
// generic map; it adds K to its input at width W.
module sv_scale #(parameter int W = 4,
                  parameter int K = 0) (
  input  logic [7:0]   a,
  output logic [W-1:0] y,
  output logic [7:0]   w_o);
  assign y   = W'(a) + W'(K);
  assign w_o = 8'(W);
endmodule
