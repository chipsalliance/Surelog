// The SV leaf of SV -> VHDL -> SV.
module sleaf #(parameter int W = 2) (input logic [W-1:0] a, output logic [W-1:0] y);
  assign y = ~a;
endmodule
