// An assignment that ends in op.vh: its span ends in mid.v, at the `&`.
module mid(input a, output b);
  assign b = a &
`include "op.vh"
endmodule
