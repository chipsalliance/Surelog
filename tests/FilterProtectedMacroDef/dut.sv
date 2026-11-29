// A macro DEFINED inside a `synthesis translate_off` region does not exist
// for the synthesis view (-filterprotected): the region's text is dropped,
// and its directives with it.  fx68k defines SIMULBUGX32 next to a
// simulation-only wire and selects a use of that wire with
// `ifdef SIMULBUGX32`, which read as "Use of undeclared identifier".
module top(input logic [7:0] a, output logic [7:0] y);
// synthesis translate_off
  `define SIMUL_ONLY 1
  wire [7:0] sim_only = a + 8'd1;
// synthesis translate_on
`ifdef SIMUL_ONLY
  assign y = sim_only;
`else
  assign y = a;
`endif
endmodule
