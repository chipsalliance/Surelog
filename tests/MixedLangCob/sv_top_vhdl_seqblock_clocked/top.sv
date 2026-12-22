// MixedLangCob sv_top_vhdl_seqblock_clocked: a SystemVerilog top clocking a
// VHDL entity whose clocked process uses VHDL-2019 SEQUENTIAL BLOCKS: a
// block variable starts from its initial value (7) on every edge, a nested
// block's variable hides it and reads the process variable, which keeps
// the previous edge's input.  SV registers copies of the input and checks
// the VHDL outputs against them.  Each check_<n> output is 1 for every
// input sequence (and before the first edge).
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_seqblock_clocked
  (input  logic       clk,
   input  logic [7:0] a,
   output logic       check_1, check_2);
  logic [8:0] r1;
  logic [7:0] r3, aq, ap;
  logic       v = 1'b0;
  seq_core u (.clk(clk), .a(a), .r1(r1), .r3(r3));
  always_ff @(posedge clk) begin
    aq <= a;
    ap <= aq;
    v  <= 1'b1;
  end
  assign check_1 = !v || r1 == 9'd7 + {1'b0, aq};
  assign check_2 = !v || r3 == ap;
endmodule
