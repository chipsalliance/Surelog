// `import pkg::name;` as a block item declaration (LRM A.2.8).
package p;
  class cfg #(type T = int);
    static function void set(T v); endfunction
  endclass
  function automatic int f(); return 3; endfunction
endpackage
module top;
  int x;
  initial begin
    import p::cfg;
    import p::*;
    cfg #(int)::set(1);
    x = f();
  end
endmodule
