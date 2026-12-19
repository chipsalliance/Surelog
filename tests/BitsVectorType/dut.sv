// `$bits` / `$size` of a vector TYPE whose packed range uses a parameter
// (`$bits(logic [N-1:0])`, chipsalliance/Surelog#4719): the type is one
// operand, not the keyword and the range as two "Unsupported expression"s.
// Every instance folds the width of its own parameter value.
module m #(parameter int N = 2) (output int b, output int sz, output int b2);
  localparam int W = $bits(logic [N-1:0]);
  assign b = W;
  assign sz = $size(bit [N:0]);
  assign b2 = $bits(logic [$clog2(N+1)-1:0][3:0]);
endmodule

// overrides: the default and an override.
module cell_b #(parameter int W = 4) (output int o);
  localparam int SIZE = $bits(logic [W-1:0]);
  assign o = SIZE;
endmodule

// clog: a bound computed by $clog2.
module clog #(parameter int DEPTH = 16) (output int o);
  localparam int AW = $clog2(DEPTH);
  localparam int BW = $bits(logic [AW-1:0]);
  assign o = BW;
endmodule

module top(output c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12);
  localparam int N = 5;
  localparam int SIZE = $bits(logic [N-1:0]);
  // Controls: a literal range (literal), a declared vector (value).
  localparam int LIT = $bits(logic [4:0]);
  logic [N-1:0] v;
  localparam int VSIZE = $bits(v);
  int b4, s4, w4, b9, s9, w9, ca, cb, cl;
  m #(4) u4 (.b(b4), .sz(s4), .b2(w4));
  m #(9) u9 (.b(b9), .sz(s9), .b2(w9));
  cell_b a(.o(ca));
  cell_b #(.W(9)) b(.o(cb));
  clog k(.o(cl));
  assign c1 = SIZE == 5;
  assign c2 = LIT == 5;
  assign c3 = VSIZE == 5;
  assign c4 = b4 == 4;
  assign c5 = s4 == 5;
  assign c6 = w4 == 12;
  assign c7 = b9 == 9;
  assign c8 = s9 == 10;
  assign c9 = w9 == 16;
  assign c10 = ca == 4;
  assign c11 = cb == 9;
  assign c12 = cl == 4;
endmodule
