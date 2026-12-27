// The definition holds the net declaration assignments (#4924), as the
// elaborated instance does; a variable initializer and a port are not one.
module dut(input logic [3:0] a, input logic b, output logic [3:0] o,
           output logic p);
  wire [3:0] t = a ^ 4'h5;
  wire u = b, v = ~b;
  tri [1:0] w [2] = '{2'b01, 2'b10};
  logic x = 1'b0;
  assign o = t;
  assign p = u & v & w[0][0] & x;
endmodule
