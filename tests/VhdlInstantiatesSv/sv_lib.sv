// SystemVerilog modules instantiated from VHDL.
module sv_reg #(parameter int W = 4) (
  input  logic         clk,
  input  logic [W-1:0] d,
  output logic [W-1:0] q
);
  always_ff @(posedge clk) q <= d;
endmodule

// A module with a child: its whole subtree moves under the VHDL instance.
module sv_pipe #(parameter int W = 4, parameter int DEPTH = 2) (
  input  logic         clk,
  input  logic [W-1:0] d,
  output logic [W-1:0] q
);
  logic [W-1:0] s [DEPTH+1];
  assign s[0] = d;
  for (genvar i = 0; i < DEPTH; i++) begin : stage
    sv_reg #(.W(W)) r (.clk(clk), .d(s[i]), .q(s[i+1]));
  end
  assign q = s[DEPTH];
endmodule

module sv_inv (input logic a, output logic y);
  assign y = ~a;
endmodule
