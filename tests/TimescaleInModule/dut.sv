// `timescale inside a module (an included timescale.v): a warning, PP0129.
module top(output logic o);
`timescale 1ns/10ps
  assign o = 1'b1;
endmodule
