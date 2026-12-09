// A defparam on a LOCAL parameter is illegal (LRM 6.20.1, 27.2): a
// localparam, or a `parameter` declared in a generate block.  Surelog reports
// it (ELAB_LOCALPARAM_OVERRIDE) and must not apply it: r keeps P = 0 (1 bit)
// and L keeps 2, while the legal defparam on W still applies (W = 5).
module gen;
  for (genvar g = 0; g < 1; g++) begin : loop
    parameter P = g;
    logic [P:0] r;
  end
endmodule

module child #(parameter W = 1);
  localparam L = 2;
  logic [W-1:0] w;
  logic [L-1:0] l;
endmodule

module top;
  gen g0 ();
  defparam g0.loop[0].P = 3;
  child c ();
  defparam c.W = 5;
  defparam c.L = 7;
endmodule
