// MixedLangCob sv_top_vhdl_case_generate: a SystemVerilog top instantiating
// one VHDL entity four times; its generics (natural, boolean) select an
// arm of a VHDL case generate and of an if / else generate.  check_1 is 1
// for every input value.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_case_generate (
  input  logic [7:0] a, b,
  output logic [7:0] y0, y1, y2, y3,
  output logic check_1);
  sel_ent #(.MODE(0), .INV(1'b0)) u0 (.a(a), .b(b), .y(y0));
  sel_ent #(.MODE(1), .INV(1'b1)) u1 (.a(a), .b(b), .y(y1));
  sel_ent #(.MODE(2), .INV(1'b0)) u2 (.a(a), .b(b), .y(y2));
  sel_ent #(.MODE(7), .INV(1'b1)) u3 (.a(a), .b(b), .y(y3));
  assign check_1 = y0 == 8'(a + b) && y1 == ~(a ^ b)
                   && y2 == (a & b) && y3 == ~(a & b);
endmodule
