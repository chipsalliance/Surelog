// The defaults of the input ports b and en are nodes of this file: an
// instance in another file must read them here, not in its own file.
module sub (
  input logic [7:0] a,
  input logic [7:0] b = 8'h10,
  input logic en = 1'b1,
  output logic [7:0] y
);
  assign y = en ? a + b : a;
endmodule
