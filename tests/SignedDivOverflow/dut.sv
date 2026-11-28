// INT64_MIN / -1 and INT64_MIN % -1 overflow a signed 64-bit division, and
// on x86 both raise SIGFPE: folding these localparams killed the compiler
// (ivtest br_gh199b).  The result wraps: q2 = 64'h8000_0000_0000_0000,
// m2 = 0.
module top();
  localparam signed [63:0] n2 = 64'h8000_0000_0000_0000;
  localparam signed [63:0] d2 = 64'hFFFF_FFFF_FFFF_FFFF;
  localparam signed [63:0] q2 = n2 / d2;
  localparam signed [63:0] m2 = n2 % d2;
endmodule
