// LRM 8.18: a `local` member is visible only inside its class, a
// `protected` one inside its class and the classes derived from it.  The
// five accesses marked ERR are rejected (sv-tests 8.18 encapsulation); the
// rest are legal and silent, including a method body defined OUT of its
// class (`function int b_cls::peek(...)`, the UVM style), which reads a
// local member of another instance of its own class.
class a_cls;
  local int a_loc = 21;
  protected int a_prot = 22;
  int a = 23;
endclass

class b_cls extends a_cls;
  local int b_loc = 31;
  protected int b_prot = 32;
  int b = 33;
  function void fun();
    $display(b_loc, b_prot, a_prot, a);    // all legal
    $display(a_loc);                       // ERR: inherited local
  endfunction
  extern function int peek(b_cls other);
endclass

function int b_cls::peek(b_cls other);
  return other.b_loc + other.a_prot;       // legal: own class / subclass
endfunction

module top;
  b_cls b_obj;
  initial begin
    b_obj = new;
    $display(b_obj.b);                     // legal: public
    $display(b_obj.b_loc);                 // ERR: local
    $display(b_obj.b_prot);                // ERR: protected
    $display(b_obj.a_loc);                 // ERR: inherited local
    $display(b_obj.a_prot);                // ERR: inherited protected
    $display(b_obj.peek(b_obj));
  end
endmodule
