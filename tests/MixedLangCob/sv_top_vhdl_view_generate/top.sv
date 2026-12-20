// MixedLangCob sv_top_vhdl_view_generate: a SystemVerilog top whose FOR
// GENERATE instantiates a VHDL entity with a MODE-VIEW port (`view ch_v`)
// four times, each port bound to an element ch[i] of an SV unpacked array
// of the VHDL record type (imported in SV), the entity's generic K set from
// the genvar.  SV drives each element's inputs, the VHDL entity its
// outputs.  Each check_<n> output is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_view_generate
  import chan_pkg::*;
  (input  logic [7:0] x,
   input  logic [7:0] y,
   output logic check_1, check_2, check_3);
  ch_t ch [4];
  for (genvar i = 0; i < 4; i++) begin : g
    assign ch[i].a = x;
    assign ch[i].b = y ^ 8'(i);
    chan_add #(.K(3 * i)) u (.p(ch[i]));
  end
  assign check_1 = ch[0].s == {1'b0, x} + {1'b0, y}
                && ch[1].s == {1'b0, x} + {1'b0, y ^ 8'd1} + 9'd3;
  assign check_2 = ch[2].s == {1'b0, x} + {1'b0, y ^ 8'd2} + 9'd6
                && ch[3].s == {1'b0, x} + {1'b0, y ^ 8'd3} + 9'd9;
  assign check_3 = ch[0].gt == (x > y) && ch[3].gt == (x > (y ^ 8'd3));
endmodule
