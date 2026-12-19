// MixedLangCob sv_top_vhdl_generic_package: a SystemVerilog top setting
// the generics of a VHDL entity that instantiates a VHDL GENERIC PACKAGE
// with them (`package sp is new work.sat_gpkg generic map (W => W, LIMIT
// => LIMIT)`): a saturating adder at the defaults (8 bits, limit 200) and
// at W = 6, LIMIT = 50, beside an entity using a library-level instance of
// the same package (4 bits, limit 9).  Each check_<n> output is 1 for
// every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_generic_package
  (input  logic [7:0] a, b,
   output logic [7:0] y8,
   output logic check_1, check_2, check_3, check_4);
  logic [5:0] y6;
  logic [3:0] y4;
  logic t8, t6;
  logic [8:0] s8;
  logic [6:0] s6;
  logic [4:0] s4;
  scaler u8 (.a(a), .b(b), .y(y8), .top(t8));
  scaler #(.W(6), .LIMIT(50)) u6 (.a(a[5:0]), .b(b[5:0]), .y(y6), .top(t6));
  sat4_ent u4 (.a(a[3:0]), .b(b[7:4]), .y(y4));
  assign s8 = a + b;
  assign s6 = a[5:0] + b[5:0];
  assign s4 = a[3:0] + b[7:4];
  assign check_1 = (y8 == (s8 > 200 ? 8'd200 : s8[7:0])) && (t8 == (y8 == 8'd200));
  assign check_2 = (y6 == (s6 > 50 ? 6'd50 : s6[5:0])) && (t6 == (y6 == 6'd50));
  assign check_3 = (y4 == (s4 > 9 ? 4'd9 : s4[3:0]));
  assign check_4 = (y8 <= 200) && (y6 <= 50) && (y4 <= 9);
endmodule
