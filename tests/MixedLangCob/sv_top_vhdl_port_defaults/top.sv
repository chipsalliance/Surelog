// MixedLangCob sv_top_vhdl_port_defaults: a SystemVerilog top
// instantiating a VHDL entity with input ports left unconnected -- omitted
// from a named port list, connected empty (`.b()`), and beside an
// implicit named connection (`.a`) -- so they take their VHDL default
// values, and with generics left at their defaults or overridden.  Each
// check_<n> output is 1 for every input value.
// Oracle: golden.vhd, the same top in VHDL (`open` / omitted
// associations), run under nvc (--std=2019) with every check TRUE.
// EXPECTED TO FAIL: check_2, check_3 and check_4 are not proven on
// read_uhdm's netlist: an unconnected in port of a VHDL entity with
// generics does not take its default value under SV (uhdm2rtlil #2345).
module sv_top_vhdl_port_defaults
  (input  logic [7:0] a, b,
   input  logic       en,
   output logic [7:0] y1,
   output logic check_1, check_2, check_3, check_4);
  logic [7:0] y, y2, y3, y4;
  // all ports connected, generics at their defaults
  def_ent u1 (.a(a), .b(b), .en(en), .y(y1));
  // b and en omitted: b = x"10", en = '1'
  def_ent u2 (.a(a), .y(y2));
  // b connected empty, en connected; OFS overridden
  def_ent #(.OFS(0)) u3 (.a(a), .b(), .en(en), .y(y3));
  // implicit .a, b and en at their defaults; INV overridden
  def_ent #(.INV(1'b1)) u4 (.a, .y(y4));
  assign y = y1;
  assign check_1 = (y1 == (en ? a + b + 8'd3 : a));
  assign check_2 = (y2 == a + 8'h13);
  assign check_3 = (y3 == (en ? a + 8'h10 : a));
  assign check_4 = (y4 == ~(a + 8'h13));
endmodule
