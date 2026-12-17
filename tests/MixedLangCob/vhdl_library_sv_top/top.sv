// MixedLangCob vhdl_library_sv_top: a SystemVerilog top instantiating a
// VHDL entity of work, which instantiates an entity of the VHDL library
// alu_lib (analyzed with --work=alu_lib).  Each check_<n> output is 1 for
// every input value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019,
// alu.vhd analyzed into alu_lib) with every check TRUE.
module vhdl_library_sv_top (
  input  logic [5:0] a, b,
  input  logic       op,
  output logic [5:0] y,
  output logic check_1);
  wrap #(.W(6)) u (.a(a), .b(b), .op(op), .y(y));
  assign check_1 = op ? (y == (a ^ b)) : (y == 6'(a + b));
endmodule
