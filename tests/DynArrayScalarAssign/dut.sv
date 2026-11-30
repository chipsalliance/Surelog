// A single value cannot build a dynamic array (LRM 7.5, 7.6): the assignment
// of `8'd1 << 4` to `bad` (a dynamic array declared through a typedef, whose
// dimension is only the `[0:unsized]` range of its array_typespec; ivtest
// br_gh265) and of a sized constant to `bad2` are the two errors.  new[],
// copies, concatenations and patterns are legal.
module top;
  typedef bit [3:0] at[];
  at a, b, bad;
  bit [3:0] bad2[];
  int q[$];
  initial begin
    a = new[4];
    b = new[2](a);
    a = b;
    a = {4'h1, 4'h2};
    a = '{1, 2};
    q = {};
    bad = 8'd1 << 4;
    bad2 = 4'h3;
  end
endmodule
