// MixedLangCob sv_vhdl_sv_gen_nested: an SV module, instantiated in a
// VHDL for generate, that instantiates the VHDL leaf with a generic
// derived from its own parameter.
module mid_sv #(parameter int IDX = 0)
  (input  logic [7:0] a,
   output logic [7:0] y);
  leaf #(.K(2 * IDX + 1)) u_leaf (.a(a), .y(y));
endmodule
