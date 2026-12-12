// SystemVerilog instantiating a VHDL entity: by name with a parameter
// override, by position with the generic default, and in a generate loop.
module sv_and(input logic a, b, output logic y);
  assign y = a & b;
endmodule

module sv_top(input logic clk, input logic [7:0] d8, input logic [3:0] d4,
              output logic [7:0] q8, output logic [3:0] q4,
              output logic [1:0][3:0] qg, output logic y);
  logic z0, z1;
  vreg #(.W(8)) u_named (.clk(clk), .d(d8), .q(q8), .z(z0));
  vreg u_pos (clk, d4, q4, z1);
  for (genvar i = 0; i < 2; i++) begin : g
    vreg #(.W(4)) u (.clk(clk), .d(d4 ^ 4'(i)), .q(qg[i]), .z());
  end
  sv_and u_and (.a(z0), .b(z1), .y(y));
endmodule
