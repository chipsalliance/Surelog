// LRM 8.25.1: outside its own declaration, a PARAMETERIZED class is named
// through `::` only as one specialization, `C#(...)::`.  `par_cls::b` in
// `top` and in D's out-of-class method are the two errors (sv-tests
// parametrized_class_invalid_scope_resolution); inside the class, in its own
// out-of-class method (return type and body, the LRM's `C::T C::f()`
// example, hdlconvertor p193_2) and with #() it is legal, as is a plain
// class.
class plain; static int s = 1; endclass
class par_cls #(int a = 25);
  parameter int b = 23;
  extern function int f();
  function int g(); return par_cls::b; endfunction
endclass
function int par_cls::f(); return b; endfunction
class C #(int p = 1, type T = int);
  extern static function T f();
endclass
function C::T C::f();
  return p + C::p;
endfunction
class D;
  extern function int h();
endclass
function int D::h(); return par_cls::b; endfunction
module top;
  initial begin
    $display(par_cls::b);
    $display(par_cls#()::b, plain::s);
  end
endmodule
