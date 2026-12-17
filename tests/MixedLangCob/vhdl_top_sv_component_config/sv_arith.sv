// MixedLangCob vhdl_top_sv_component_config: two SV modules whose names,
// parameters and ports differ from the VHDL component they are bound to.
module sv_add #(parameter int W = 4, parameter int K = 0)
  (input  logic [W-1:0] x, y,
   output logic [W-1:0] s);
  assign s = x + y + K;
endmodule

module sv_sub #(parameter int W = 4)
  (input  logic [W-1:0] x, y,
   output logic [W-1:0] d);
  assign d = x - y;
endmodule
