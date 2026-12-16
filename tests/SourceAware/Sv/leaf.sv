`define DEFS_ONCE
`include "defs.svh"  // second include, guard arm inactive
module leaf #(parameter int W = 4) (
  input  logic         clk,
  input  logic [W-1:0] d,
`ifdef WITH_EN
  input  logic         en,   // only with WITH_EN
`else
  input  logic         en_n, // inactive arm by default
`endif
  output logic [W-1:0] q
);
  always_ff @(posedge clk) q <= d;
endmodule
