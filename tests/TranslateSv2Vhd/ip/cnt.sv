// TranslateSv2Vhd: a module in another directory, instantiated with a
// parameter override; its translation mirrors the directory.
module cnt #(parameter int W = 8) (
  input  logic         clk,
  input  logic         rst,
  input  logic         en,
  input  logic [W-1:0] d,
  output logic [W-1:0] q,
  output logic         z
);
  logic [W-1:0] r;
  always_ff @(posedge clk) begin
    if (rst) r <= '0;
    else if (en) r <= r + 1'b1;
    else r <= d;
  end
  assign q = r;
  assign z = (r == 0) ? 1'b1 : 1'b0;
endmodule
