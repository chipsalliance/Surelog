// The end of the module (and of its last assignment) is in tail.vh: the
// module's span ends in top.v, with its last token there.
module top(input a, output b);
  assign b = a;
`include "tail.vh"
