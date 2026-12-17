/* top.sv: CRLF, no final newline */
`include "defs.svh"
module top #(parameter int DW = `NESTED(8)) (
  input  logic          clk,
  input  logic [DW-1:0] data, backup,
  output logic [DW-1:0] q8, q8b, q8c,
  output logic [3:0]    q4
);
  logic [3:0] d;  `EMPTY
  logic en, en_n;
  assign d = data[3:0];
  leaf #(.W(DW)) u_named (.clk(clk), .d(data), .en_n(1'b0), .q(q8));  // named
  leaf #(DW)     u_ordered (clk, backup, en_n, q8b);                 // ordered
  leaf           u_dot (.clk, .d, .en_n, .q(q4));                    // .name
  leaf #(.W(DW)) u_open (.clk(clk), .d(data), .en_n(), .q(q8c));    // open
  localparam int `CAT(INC_,COUNT) = 1;
  localparam string S = `STR(hello);
endmodule