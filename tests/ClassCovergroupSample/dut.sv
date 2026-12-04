// Methods called on a covergroup embedded in a class (LRM 19.4).
class C;
  bit [3:0] v;
  covergroup cg;
    coverpoint v;
  endgroup
  covergroup cg2(string n) with function sample(bit [3:0] a);
    coverpoint a;
  endgroup
  function new();
    cg = new;
    cg2 = new("x");
  endfunction
  function void s();
    cg.sample();
    cg2.sample(v);
  endfunction
endclass
module top;
  initial begin C c = new; c.s(); end
endmodule
