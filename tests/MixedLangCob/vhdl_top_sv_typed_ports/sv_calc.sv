// MixedLangCob vhdl_top_sv_typed_ports: a SystemVerilog module with 2-state
// int / bit / byte ports and DEFAULT parameters, instantiated from VHDL
// with VHDL integer / bit / boolean-derived actuals.
module sv_calc #(parameter int OFS = 5, parameter bit NEG = 1'b0) (
  input  int        a,
  input  bit        f,
  input  bit  [7:0] b,
  output int        s,
  output bit        z,
  output byte       lo);
  assign s  = NEG ? -(a + OFS) : (a + OFS);
  assign z  = f ^ (b == 8'h00);
  assign lo = byte'(a) ^ b;
endmodule
