// A net declaration with a drive strength or a charge strength
// (chipsalliance/Surelog#4727): `wire (strong0, weak1) w = x;` declares the
// net and its continuous assignment, which carries the strengths, as
// `wire w; assign (strong0, weak1) w = x;` does.  The strength node used to
// be read as the data type, and the declaration was dropped.
module top(input wire x, input wire y, input wire [3:0] a,
           output wire z, output wire check_1, output wire check_2,
           output wire check_3, output wire check_4);
  // The issue's case.
  wire (strong0, weak1) w = x;
  assign z = w;
  // strength1 first, a packed range.
  wire (pull1, supply0) [3:0] v = a;
  // With a delay.
  wire (weak0, weak1) #2 d = y;
  // Two nets in one declaration.
  wire (strong0, strong1) p = x & y, q = x | y;
  // A charge strength (trireg, no assignment).
  trireg (medium) t;
  assign check_1 = (w == x);
  assign check_2 = (v == a);
  assign check_3 = (d == y);
  assign check_4 = (p == (x & y)) && (q == (x | y));
endmodule
