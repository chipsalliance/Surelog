// MixedLangCob sv_top_vhdl_enum_generic: a SystemVerilog top setting a VHDL
// entity's ENUMERATION-TYPE GENERIC (OP : op_t) to literals of the VHDL
// package's enumeration, imported in SV (op_pkg::op_sub, op_xor, op_and),
// and leaving it at its default (op_add) in one instance; the value
// generic W is set beside it.  Each check_<n> output is 1 for every input
// value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_enum_generic
  import op_pkg::*;
  (input  logic [7:0] a, b,
   output logic [7:0] ys,
   output logic check_1, check_2, check_3, check_4, check_5);
  logic [7:0] y_add, y_sub, y_xor;
  logic [3:0] y_and;
  logic [1:0] c_add, c_sub, c_xor, c_and;
  alu                         u_add (.a(a), .b(b), .y(y_add), .code(c_add));
  alu #(.OP(op_sub))          u_sub (.a(a), .b(b), .y(y_sub), .code(c_sub));
  alu #(.OP(op_xor), .W(8))   u_xor (.a(a), .b(b), .y(y_xor), .code(c_xor));
  alu #(.OP(op_and), .W(4))   u_and (.a(a[3:0]), .b(b[7:4]), .y(y_and), .code(c_and));
  assign ys = y_sub;
  assign check_1 = (y_add == a + b);
  assign check_2 = (y_sub == a - b);
  assign check_3 = (y_xor == (a ^ b));
  assign check_4 = (y_and == (a[3:0] & b[7:4]));
  assign check_5 = (c_add == 0) && (c_sub == 1) && (c_xor == 2) && (c_and == 3);
endmodule
