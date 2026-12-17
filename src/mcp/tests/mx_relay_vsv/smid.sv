// The SV middle of VHDL -> SV -> VHDL: relays its parameter to the VHDL leaf.
module smid #(parameter int W = 2) (input logic [W-1:0] a, output logic [W-1:0] y);
  vleaf #(.W(W)) u_leaf (.a(a), .y(y));
endmodule
