// MixedLangCob sv_top_vhdl_interface_refs: a SystemVerilog top
// instantiating a VHDL-2019 entity whose interface lists refer to their
// own earlier declarations -- a generic defaulted from an earlier one
// (W2 := 2 * W), a generic vector sized by W, a generic declared
// W'subtype, ports `b : std_logic_vector(a'range)` and `c : a'subtype` --
// with trailing semicolons, at W = 4 with the defaults and at W = 8 with
// W2, INIT and K overridden.  Each check_<n> output is 1 for every input
// value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: with
// the generic `K : W'subtype`, Surelog binds resize(..., W2) to the
// SIGNED resize of numeric_std (Surelog #4703).
module sv_top_vhdl_interface_refs
  (input  logic [7:0] x, y,
   output logic [15:0] p8,
   output logic check_1, check_2, check_3, check_4);
  logic [7:0] p4, z4n;
  logic [3:0] z4;
  logic [11:0] p8w;
  logic [7:0] z8;
  refs #(.W(4)) u4 (.a(x[3:0]), .b(y[3:0]), .c(y[7:4]), .y(p4), .z(z4));
  refs #(.W(8), .W2(12), .INIT(8'h0F), .K(3)) u8 (.a(x), .b(y), .c(x ^ y), .y(p8w), .z(z8));
  assign p8 = {4'h0, p8w};
  assign check_1 = (p4 == 8'(x[3:0] * y[3:0] + 1));
  assign check_2 = (z4 == (x[3:0] ^ y[7:4]));
  assign check_3 = (p8w == 12'(x * y + 3));
  assign check_4 = (z8 == {4'h0, y[3:0]});
endmodule
