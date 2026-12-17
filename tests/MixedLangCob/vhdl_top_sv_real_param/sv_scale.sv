// MixedLangCob vhdl_top_sv_real_param: an SV module with a REAL parameter,
// turned into an integer gain by $rtoi.
module sv_scale #(parameter real GAIN = 1.0, parameter int W = 8)
  (input  logic [W-1:0] a,
   output logic [W+3:0] y);
  localparam int G = $rtoi(GAIN * 4.0);
  assign y = a * G;
endmodule
