// MixedLangCob vhdl_top_sv_signed_ports: an SV module with SIGNED vector
// ports: a signed compare, an arithmetic shift and a saturating signed
// add, the results returned through signed output ports.
module sv_sat
  (input  logic signed [7:0] a, b,
   output logic signed [7:0] mx, half, sum,
   output logic              lt);
  logic signed [8:0] s9;
  assign lt   = a < b;
  assign mx   = (a > b) ? a : b;
  assign half = a >>> 1;
  assign s9   = a + b;
  assign sum  = (s9 > 9'sd127) ? 8'sd127 : (s9 < -9'sd128) ? -8'sd128 : s9[7:0];
endmodule
