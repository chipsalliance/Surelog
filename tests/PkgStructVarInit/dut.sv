// A package variable of a packed struct typedef keeps its initializer
// (#5001): `const` or not, the package holds it as a net, whose Expr is the
// initializer (a package has no continuous assignments).
package p;
  typedef struct packed {
    logic [3:0] op;
    logic       en;
  } ctl_t;
  const ctl_t CTL_NOP = '{op: 4'h9, en: 1'b1};
  ctl_t ctl_var = '{op: 4'h3, en: 1'b0};
  logic [7:0] k = 8'h5a;
endpackage

import p::*;

module top (output logic [3:0] o, output logic e, output logic [7:0] q);
  assign o = CTL_NOP.op;
  assign e = ctl_var.en;
  assign q = k;
endmodule
