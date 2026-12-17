// MixedLangCob sv_top_vhdl_generic_type: a SystemVerilog top setting a
// VHDL entity's TYPE generic (generic (type t)) to two SV types, a
// 12-bit logic vector and a 4-bit one.  check_1 is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_generic_type (
  input  logic [11:0] a, b,
  input  logic [3:0]  c, d,
  input  logic        sel,
  output logic [11:0] y,
  output logic [3:0]  z,
  output logic        check_1);
  sel_ent #(.t(logic [11:0])) u12 (.a(a), .b(b), .sel(sel), .y(y));
  sel_ent #(.t(logic [3:0]))  u4  (.a(c), .b(d), .sel(sel), .y(z));
  assign check_1 = y == (sel ? b : a) && z == (sel ? d : c);
endmodule
