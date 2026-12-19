// A port connected twice by name in one instance (LRM 23.3.2.2): EL0563 on
// the second connection, pointing at the first, which stays the only
// binding.  The implicit `.p` form and the empty `.p()` form count as named
// connections (chipsalliance/Surelog#4721).
module sink(input wire pin, input wire q);
endmodule

module a(input wire p, input wire q);
endmodule

module top(input wire x, y, p, q);
  // The issue's reproducer.
  sink u1(.pin(x), .pin(y));
  sink u2(.pin(x), .q(y), .pin(y));
  // duplicate-empty, duplicate-implicit
  a d1(.p(), .p(q), .q);
  a d2(.p, .p(q), .q);
  // Controls: one connection, an explicit one with `.*`, ordered
  // connections, and the same formals on separate instances.
  sink c1(.pin(x));
  a c2(.p(q), .*);
  a c3(p, p);
  a c4(.p, .q), c5(.p, .q);
endmodule
