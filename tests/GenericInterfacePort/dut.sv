// A GENERIC interface port -- `interface i` or `interface.mp i` (LRM 25.7)
// -- refers to the interface each instance connects.  It was elaborated as a
// plain logic net, so every `i.member` was an unresolved hierarchical
// reference (UH0725), for positional, named and modport connections alike.
interface ebus_i;
  logic [3:0] Q;
  logic [3:0] R;
  modport mp(input Q, output R);
endinterface

module sub(interface.mp i);
  assign i.R = i.Q + 4'd1;
endmodule

module sub2(interface i, output logic [3:0] P);
  assign P = i.Q ^ i.R;
endmodule

module top(input logic [3:0] d, output logic [3:0] r, output logic [3:0] p);
  ebus_i e();
  assign e.Q = d;
  sub s1(e.mp);
  sub2 s2(.i(e), .P(p));
  assign r = e.R;
endmodule
