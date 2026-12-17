// MixedLangCob vhdl_gen_sv_instances: two SystemVerilog modules
// instantiated from VHDL generate statements, their parameter set from the
// generate index.
module sv_add #(parameter int K = 0) (input logic [7:0] x, output logic [7:0] y);
  assign y = 8'(x + 8'(K));
endmodule

module sv_rot #(parameter int K = 0) (input logic [7:0] x, output logic [7:0] y);
  assign y = (x << K) | (x >> (8 - K));
endmodule
