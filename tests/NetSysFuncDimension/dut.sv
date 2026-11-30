// A net may not have a queue dimension (LRM 6.7.1): `wire q [$];` and
// `wire q [$:3];` are errors (COMP_INVALID_NET_TYPE).  A fixed dimension
// sized by a system function is legal -- the check used to look for ANY `$`
// in the dimension, so `wire w [$clog2(N)];` was rejected too.
module top;
  localparam int N = 8;
  wire [3:0] w [$clog2(N)];
  wire [3:0] v [$bits(w[0])];
  wire q [$];
  wire qb [$:3];
  assign w[0] = 4'h1;
  assign v[0] = w[0];
endmodule
