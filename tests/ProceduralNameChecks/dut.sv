// A name used in a randsequence production or in a $unit function that the
// design declares nowhere is undeclared (UH0737); `obj.c.constraint_mode(0)`
// names a constraint block (LRM 18.9); `super.new(...)` may be followed by
// more statements in a constructor with no ports; `$bits` of a real is
// illegal (CP0384); a parallel module path joins terminals of one width
// (CP0385); a UDP instance takes at most two delays (CP0386); an automatic
// variable is not used in a nonblocking assignment's event control (CP0366).
function int unit_f();
  int x;
  if (no_such_switch) x = 1;  // UH0737
  return x;
endfunction
class base_t;
  int v;
  function new(int val); v = val; endfunction
endclass
class foo_t extends base_t;
  rand int b;
  string s;
  constraint c1 { b == 5; }
  function new();
    super.new(42);
    s = "42";
  endfunction
endclass
module lwr(output [7:0] out, input in);
  assign out = {8{in}};
  specify
    (in => out) = 2;  // CP0385
  endspecify
endmodule
primitive inv_u (out, in);
  output out; input in;
  table 0 : 1; 1 : 0; endtable
endprimitive
module top;
  localparam w = $bits(1.0);  // CP0384
  wire u1, u2;
  inv_u #(1, 2) ok_u (u1, i);
  inv_u #(1, 2, 3) bad_u (u2, i);  // CP0386
  reg g;
  task automatic auto_t;
    reg loc;
    g <= @(loc) 0;  // CP0366
  endtask
  wire [7:0] o;
  reg i;
  foo_t f;
  lwr dut(o, i);
  function int F();
    int x;
    randsequence (main)
      main : first;
      first : { if (undeclared_sel) x = 10; else x = 5; };  // UH0737
    endsequence
    return x;
  endfunction
  initial begin
    f = new;
    f.c1.constraint_mode(0);
  end
endmodule
