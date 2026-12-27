// The definition holds the initializers of its variables as the Expr of
// their nets; the elaborated instance is unchanged.
module dut(input logic [3:0] a, output logic [3:0] o);
  logic [3:0] u = 4'h3;
  reg r = 1'b1;
  bit [1:0] b = 2'b10;
  int i = 7;
  logic [3:0] v = a;
  assign o = u ^ v ^ {r, b, i[0]};
endmodule
