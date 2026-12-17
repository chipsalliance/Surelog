// MixedLangCob sv_top_vhdl_clocked: a SystemVerilog top clocking a VHDL
// entity (an accumulator and an enable counter, rising_edge process with
// synchronous reset) at two widths, and an SV always_ff reference model of
// each.  Each check_<n> output is 1 in every cycle (registers start at 0).
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_clocked
  (input  logic       clk, rst, en,
   input  logic [7:0] d,
   output logic [7:0] q,
   output logic check_1, check_2, check_3);
  logic [7:0]  q8, rq8;
  logic [3:0]  c8, rc8, c4;
  logic [11:0] q12, rq12;
  acc #(.W(8))  u8  (.clk(clk), .rst(rst), .en(en), .d(d), .q(q8), .cnt(c8));
  acc #(.W(12)) u12 (.clk(clk), .rst(rst), .en(!en), .d({4'b0, d}), .q(q12), .cnt(c4));
  always_ff @(posedge clk)
    if (rst) begin
      rq8 <= '0; rc8 <= '0; rq12 <= '0;
    end else begin
      if (en) begin
        rq8 <= rq8 + d;
        rc8 <= rc8 + 4'd1;
      end else
        rq12 <= rq12 + {4'b0, d};
    end
  assign q = q8;
  assign check_1 = (q8 == rq8);
  assign check_2 = (c8 == rc8);
  assign check_3 = (q12 == rq12);
endmodule
