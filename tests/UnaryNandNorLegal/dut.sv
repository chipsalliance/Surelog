// The unary reductions, after a binary operator too, and the binary
// ~^ / ^~ remain legal.
module dut(input logic [3:0] a, b, output logic y1, y2, y5, y6,
            output logic [3:0] y3, y4);
  localparam logic P = ~&4'b1111;
  assign y1 = ~&a;
  assign y2 = ~|a;
  assign y3 = a ~^ b;
  assign y4 = a ^~ b;
  assign y5 = a[0] & ~&b;
  assign y6 = a[1] | ~|b;
endmodule
