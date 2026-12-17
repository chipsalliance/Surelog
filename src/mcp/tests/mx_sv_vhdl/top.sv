// An SV parent of a VHDL entity: the representative edit reconnects
// u_fast.d from data to backup.
module top (input logic clk, input logic [7:0] data, input logic [7:0] backup,
            input logic [3:0] data4, output logic [7:0] q8,
            output logic [3:0] q4);
  vreg #(.W(8)) u_fast (.clk(clk), .d(data), .q(q8));
  vreg          u_slow (clk, data4, q4);
endmodule
