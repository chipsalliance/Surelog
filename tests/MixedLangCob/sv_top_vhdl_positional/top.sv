// MixedLangCob sv_top_vhdl_positional: a SystemVerilog top instantiating a
// VHDL entity with POSITIONAL parameter overrides (#(6, 3) leaves the
// third generic at its default; #(6, 0, 1) sets all three) and POSITIONAL
// port connections, in the VHDL port order.  check_1 is 1 for every
// input value.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: Surelog reports UH0701 on u2's last positional port
// when every generic is overridden (#4639).
module sv_top_vhdl_positional (
  input  logic [5:0] a, b, c,
  output logic [5:0] y1, y2,
  output logic check_1);
  mac #(6, 3)    u1 (a, b, c, y1);
  mac #(6, 0, 1) u2 (a, b, c, y2);
  logic [5:0] m;
  assign m = 6'(a * b);
  assign check_1 = y1 == 6'(m + c + 6'd3) && y2 == 6'(6'd0 - 6'(m + c));
endmodule
