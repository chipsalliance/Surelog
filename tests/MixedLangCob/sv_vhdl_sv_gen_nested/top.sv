// MixedLangCob sv_vhdl_sv_gen_nested: generates nested in both
// directions -- an SV generate instantiates a VHDL entity, whose VHDL
// for / if generates instantiate an SV module, which instantiates a VHDL
// leaf: SV -> VHDL -> SV -> VHDL, with each generic computed from the
// enclosing generate's index.  Each check_<n> output is 1 for every
// input value.
// Oracle: golden.vhd, top.sv and mid_sv.sv written in VHDL, run under
// nvc (--std=2019) with every check TRUE.
module sv_vhdl_sv_gen_nested
  (input  logic [7:0] a0, a1, a2,
   output logic [7:0] e1,
   output logic check_1, check_2, check_3);
  logic [15:0] y0;
  logic [23:0] y1;
  logic [7:0]  e0;
  for (genvar g = 0; g < 2; g++) begin : blk
    if (g == 0) begin : two
      mid_vhd #(.N(2), .EXTRA(1'b0)) u (.a({a1, a0}), .y(y0), .e(e0));
    end else begin : three
      mid_vhd #(.N(3), .EXTRA(1'b1)) u (.a({a2, a1, a0}), .y(y1), .e(e1));
    end
  end
  // lane i adds 2*i+1; the extra lane of N=3 adds 7 to lane 0's input
  assign check_1 = (y0[7:0] == a0 + 8'd1) && (y0[15:8] == a1 + 8'd3) && (e0 == 8'd0);
  assign check_2 = (y1[7:0] == a0 + 8'd1) && (y1[15:8] == a1 + 8'd3) &&
                   (y1[23:16] == a2 + 8'd5);
  assign check_3 = (e1 == a0 + 8'd7);
endmodule
