// Positional instances of modules the parser has not seen yet parse as
// primitive (Udp) instantiations; they must still get a ref_module.
module top (input logic clk, input logic [7:0] d, input logic [3:0] d4,
            output logic [7:0] q, output logic [3:0] q4);
  leaf u_pos (clk, d, q);
  leaf #(.W(4)) u_param (clk, d4, q4);
endmodule
