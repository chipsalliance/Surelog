// TranslateSv2Vhd: the top, translated; its combinational process becomes
// a process (all) over variables.
module top (
  input  logic       clk, rst, en,
  input  logic [3:0] d,
  output logic [3:0] q,
  output logic       z,
  output logic [3:0] m
);
  cnt #(.W(4)) u (.clk(clk), .rst(rst), .en(en), .d(d), .q(q), .z(z));
  always_comb begin
    m = d & ~q;
    if (en) m = d ^ q;
  end
endmodule
