// An index-keyed pattern on a packed vector whose values are not constant
// is kept as a pattern; a constant one is still folded.
module dut(input logic [7:0] a,
           output logic [7:0] agg, output logic [7:0] dflt,
           output logic [7:0] cst);
  assign agg  = '{7: a[0], 6: a[0], default: a[1]};
  assign dflt = '{default: a[2]};
  assign cst  = '{7: 1'b1, 0: 1'b1, default: 1'b0};
endmodule
