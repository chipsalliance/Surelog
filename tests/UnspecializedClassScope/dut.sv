// LRM 8.25.1: outside its own declaration, a PARAMETERIZED class is named
// through `::` only as one specialization, `C#(...)::`.  `par_cls::b` in
// `top` is the one error (sv-tests
// parametrized_class_invalid_scope_resolution); inside the class, in an
// out-of-class method body and with #() it is legal, as is a plain class.
class plain; static int s = 1; endclass
class par_cls #(int a = 25);
  parameter int b = 23;
  extern function int f();
  function int g(); return par_cls::b; endfunction
endclass
function int par_cls::f(); return b; endfunction
module top;
  initial begin
    $display(par_cls::b);
    $display(par_cls#()::b, plain::s);
  end
endmodule
