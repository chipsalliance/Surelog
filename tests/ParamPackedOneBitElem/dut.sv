// An element select of a packed parameter whose elements are ONE bit wide
// (uhdm2rtlil#2590): `ResetValues[k]` of `logic [1:0][Width-1:0]
// ResetValues` with Width 1, OpenTitan / Caliptra prim_count's pair of
// counter reset values.  The select was left unfolded, and the unfolded
// `ResetValues[1]`, handed down to a flop whose own parameter is also named
// ResetValue, read as an expression loop (EL0542): the flop reset to 0
// instead of 1.  Width 2 is the control.  Every c<n> is 1 (Verilator 5.054,
// read_slang) and folds to 1.
module gflop #(parameter int Width = 1, parameter logic [Width-1:0] ResetValue = 0)
  (output logic [Width-1:0] q_o);
  assign q_o = ResetValue;
endmodule

module pflop #(parameter int Width = 1, parameter logic [Width-1:0] ResetValue = 0)
  (output logic [Width-1:0] q_o);
  if (1) begin : gen_generic
    gflop #(.ResetValue(ResetValue), .Width(Width)) u_impl (.q_o);
  end
endmodule

module cnt #(parameter int Width = 2, parameter logic [Width-1:0] ResetValue = '0)
  (output logic [1:0][Width-1:0] q_o);
  localparam logic [1:0][Width-1:0] ResetValues = {{Width{1'b1}} - ResetValue, ResetValue};
  for (genvar k = 0; k < 2; k++) begin : gen_cnts
    pflop #(.Width(Width), .ResetValue(ResetValues[k])) u_flop (.q_o(q_o[k]));
  end
endmodule

module top(output c1, c2, c3, c4, c5, c6);
  logic [1:0][0:0] q1;
  logic [1:0][1:0] q2;
  cnt #(.Width(1)) u_cnt1 (.q_o(q1));
  cnt #(.Width(2)) u_cnt2 (.q_o(q2));
  localparam logic [1:0][0:0] P = {1'b1, 1'b0};
  localparam logic [0:2][0:0] A = {1'b0, 1'b1, 1'b1};
  assign c1 = q1 == 2'b10;
  assign c2 = q2 == 4'b1100;
  assign c3 = P[1] == 1'b1;
  assign c4 = P[0] == 1'b0;
  assign c5 = A[0] == 1'b0;
  assign c6 = A[2] == 1'b1;
endmodule
