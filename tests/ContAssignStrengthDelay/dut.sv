// A continuous assignment with both a drive strength and a delay: the
// strength was consumed, then the delay was taken for the assignment list,
// which left the module with no assignment and crashed the UHDM lint pass.
// Each assignment keeps its strengths, its delay and both operands.
module top(input wire x, output wire z, w, d, s);
  assign (strong0, weak1) #2 z = x;
  assign (pull0, strong1) #(1, 3) w = ~x, d = x;
  // Controls: the delay alone, the strength alone.
  assign #4 d = x;
  assign (weak0, weak1) s = x;
endmodule
