// The SystemVerilog top: a named and a positional instance, a generate loop.
module top (input logic clk, input logic [7:0] data, input logic [7:0] backup,
            input logic [3:0] data4, output logic [7:0] q8,
            output logic [3:0] q4, output logic [1:0][3:0] qg);
  logic [7:0] mixed;
  assign mixed = data ^ backup;
  leaf #(.W(8)) u_fast (.clk(clk), .d(data), .q(q8));
  leaf          u_slow (clk, data4, q4);
  for (genvar i = 0; i < 2; i++) begin : g
    leaf #(.W(4)) u (.clk(clk), .d(mixed[4*i+:4]), .q(qg[i]));
  end
endmodule
