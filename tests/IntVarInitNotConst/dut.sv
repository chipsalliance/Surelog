// A variable's declaration initializer is not its value: an `int` / `integer`
// port with a default, or a variable a flop drives, must stay a reference
// wherever it is read (uhdm2rtlil #2475).  A const variable still folds.
module c2 (input int li, output int o);
  assign o = li;
endmodule
module t3 (input int li = 0, input int lj = 5, input integer lk = 6,
           input logic clk, output int y, output int z, output int w,
           output int q, output integer r, output int k);
  int v = 7;
  const int K = 3;
  always_ff @(posedge clk) v <= lj;
  c2 dut (.li(li + 1), .o(y));
  c2 dut2 (.li(v), .o(q));
  assign z = lj;
  assign w = v;
  assign r = lk;
  assign k = K;
endmodule
