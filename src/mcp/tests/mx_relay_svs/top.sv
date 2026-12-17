// The SV top of SV -> VHDL -> SV.
module top #(parameter int TW = 6) (input logic [TW-1:0] a, output logic [TW-1:0] y);
  vmid #(.W(TW)) u_mid (.a(a), .y(y));
endmodule
