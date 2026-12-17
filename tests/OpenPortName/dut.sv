// An open named connection (.en_n()) keeps the formal's name on the
// definition-side ref_module port.
module leaf (input logic clk, input logic en_n, input logic d,
             output logic q);
  always_ff @(posedge clk) if (!en_n) q <= d;
endmodule

module top (input logic clk, input logic d, output logic q);
  leaf u_open (.clk(clk), .en_n(), .d(d), .q(q));
endmodule
