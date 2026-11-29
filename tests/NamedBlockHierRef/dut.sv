// Hierarchical references the resolver could not bind (UH0725
// "Unresolved hierarchical reference"):
//  * `top.b.x` / `top.c.x`: a variable of a named begin / fork of one of the
//    module's processes (ivtest block_only_with_var_def);
//  * `top.o.n.k`: a named block nested in another;
//  * `sub.i`: a path whose HEAD is a named block, referenced from an always
//    block cloned BEFORE the initial that declares it (ivtest sv_var_init2);
//  * `other.v`: the head names ANOTHER top-level instance (hdlconvertor
//    p728, ivtest timeliteral);
//  * `top.ev`: a named event (ivtest pr572b);
//  * `u.arr[1]`: an array net of a sub-instance (ivtest pr1903324);
//  * `gen.t.y`: a variable of a task declared in a generate scope (ivtest
//    pr1988310).
module child;
  wire [3:0] arr [1:0];
endmodule

module other;
  integer v;
endmodule

module top;
  event ev;
  child u();
  initial begin : b
    reg x;
  end
  initial fork : c
    reg x;
  join
  initial begin : o
    begin : n
      reg k;
    end
  end
  always @(sub.i) sub.j = sub.i;
  initial begin : sub
    integer i;
    integer j;
  end
  if (1) begin : gen
    task t;
      reg y;
      y = 1'b0;
    endtask
  end
  initial begin
    top.b.x = 1'b0;
    top.c.x = 1'b1;
    top.o.n.k = 1'b1;
    other.v = 1;
    -> top.ev;
    if (u.arr[1] == 4'h0) gen.t.y = 1'b1;
  end
endmodule
