// MixedLangCob sv_top_vhdl_expr_actuals: a SystemVerilog top connecting
// EXPRESSIONS to a VHDL entity's ports -- a concatenation, a
// replication, a part-select, an xor, a reduction and a sized literal on
// the inputs, and a part-select and a concatenation of part-selects as
// the nets of the outputs.  Each check_<n> output is 1 for every input
// value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_expr_actuals
  (input  logic [7:0] x,
   input  logic [3:0] n,
   output logic [15:0] w,
   output logic check_1, check_2, check_3, check_4);
  logic [3:0] z1, z2;
  mix4 u1 (.a({n, x[7:4]}), .b(x[3:0] ^ n), .s(&n),
           .y(w[15:8]), .z({z1[1:0], z1[3:2]}));
  mix4 u2 (.a({2{n}}), .b(4'd5), .s(1'b1), .y(w[7:0]), .z(z2));
  logic [3:0] bb;
  assign bb = x[3:0] ^ n;
  assign check_1 = (w[15:8] == ((&n) ? ({n, x[7:4]} ^ {bb, bb}) : {n, x[7:4]}));
  assign check_2 = ({z1[1:0], z1[3:2]} == bb + 4'd1);
  assign check_3 = (w[7:0] == ({n, n} ^ 8'h55));
  assign check_4 = (z2 == 4'd6);
endmodule
