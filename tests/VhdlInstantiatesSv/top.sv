// The SystemVerilog top: sv_reg is also instantiated from here, with its own
// parameter value, next to the VHDL entity.
module top (input logic clk, input logic a, input logic [5:0] d,
            output logic [5:0] q, output logic [5:0] p, output logic [1:0] y,
            output logic [3:0] r);
  vtop u_vhdl (.clk(clk), .a(a), .d(d), .q(q), .p(p), .y(y));
  sv_reg u_sv (.clk(clk), .d(d[3:0]), .q(r));
endmodule
