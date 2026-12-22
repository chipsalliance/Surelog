// MixedLangCob sv_top_vhdl_integer64_ports: a SystemVerilog top binding a
// 40-bit vector to a VHDL `integer range 0 to 2**40 - 1` port, a longint to
// a VHDL `integer` output, and 64-bit (longint) parameters -- 2**36, 2**37
// and -2**40 -- to a VHDL integer generic (VHDL-2019 INTEGER spans 64
// bits).  Each check_<n> output is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_integer64_ports
  (input  logic [39:0] a,
   output logic check_1, check_2, check_3);
  localparam longint G1 = 64'sd1 <<< 36;
  localparam longint G2 = 64'sd1 <<< 37;
  localparam longint G3 = -(64'sd1 <<< 40);
  longint y1, y2, y3;
  logic [31:0] h1;
  wide_add #(.G(G1)) u1 (.a(a), .y(y1), .h(h1));
  wide_add #(.G(G2)) u2 (.a(a), .y(y2), .h());
  wide_add #(.G(G3)) u3 (.a(a), .y(y3), .h());
  assign check_1 = y1 == G1 + longint'({24'd0, a});
  assign check_2 = y2 - y1 == G1 && y3 == longint'({24'd0, a}) + G3;
  assign check_3 = h1 == {2'b00, a[39:10]};
endmodule
