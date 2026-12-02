// `output reg [31:0] x = 1, y = 2` initializes the output VARIABLES
// (`initial x = 1;`); only an input port has a default value (LRM 23.2.2.4).
// The unconnected instance used to get `x`'s initializer as its high_conn (a
// constant driving an output), and the continuation port `y` lost its `= 2`.
module M(output reg [31:0] x = 1, y = 2, input [3:0] a = 4'd3, b = 4'd5);
endmodule
module top;
  M i_m ();
endmodule
