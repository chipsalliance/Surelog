// A nested module without ports that is never instantiated is implicitly
// instantiated under its own name (LRM 23.4): outer.inner resolves; a nested
// module WITH ports, or an unknown name, stays an unresolved reference.
module outer;
  module inner;
    int a;
  endmodule
  module withports(input logic x);
  endmodule
endmodule
module t;
  initial begin
    $display("%m", outer.inner);
    $display("%m", outer.withports);
    $display("%m", outer.nothere);
  end
endmodule
