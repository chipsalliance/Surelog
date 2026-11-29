// A sequential UDP's `initial q = 1'b0;` names the UDP's own `reg q`.  The
// elaborator resolved it through the INSTANTIATING module's scope, which has
// a wire of the same name, so the initial wrote that wire and UhdmLint
// reported "Illegal lhs of type wire "q"" (ivtest br_ml20190806a, pr298).
// The reference now binds to the UDP's output (work@latch.q).
primitive latch(q, e, d);
  output q;
  input  e;
  input  d;
  reg    q;
  initial q = 1'b0;
  table
  // e d : q : q+
     1 1 : ? : 1 ;
     1 0 : ? : 0 ;
     0 ? : ? : - ;
  endtable
endprimitive

module top(input e, input d, output q);
  latch u(q, e, d);
endmodule
