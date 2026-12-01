// A loop generate construct that is the whole else arm of an if-generate,
// without begin/end (LRM 27.5: still a generate block).  The loop must be
// unrolled (arr[0], arr[1]); it used to elaborate as one plain scope `arr`
// with the genvar unbound (black-parrot bp_tlb mem_array_1g).
module dff(input clk, input [3:0] d, output logic [3:0] q);
  always_ff @(posedge clk) q <= d;
endmodule

module dut #(parameter N = 2) (input clk, input [3:0] d,
                               output [N-1:0][3:0] q);
  if (N == 0) begin assign q = '0; end
  else
    for (genvar i = 0; i < N; i++)
      begin : arr
        dff r(.clk(clk), .d(d), .q(q[i]));
      end
endmodule
