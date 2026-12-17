// MixedLangCob vhdl_top_sv_params: a SystemVerilog module whose
// parameters of four kinds (int, bit, an untyped string, logic [3:0]) are
// set from a VHDL component instance; each value is observable on a port.
module sv_gen #(parameter int N = 1,
                parameter bit B = 1'b0,
                parameter S = "ab",
                parameter logic [3:0] V = 4'b0000) (
  input  logic [7:0] x,
  output logic [7:0] y,
  output logic       b_o,
  output logic [7:0] s_len,
  output logic [7:0] s_c,
  output logic [3:0] v_o);
  assign y     = 8'(x + 8'(N));
  assign b_o   = B;
  assign s_len = 8'($bits(S) / 8);
  assign s_c   = S[$bits(S)-1 -: 8];
  assign v_o   = V;
endmodule
