// Semantic checks UhdmLint was missing (each module holds one error):
//  * an edge event on a real (LRM 9.4.2)               -> UH0753
//  * a bit select of a scalar real (LRM 6.12)          -> UH0714
//  * a fork other than join_none in a function (13.4)  -> UH0765
//  * a return inside a fork (9.6.1)                    -> UH0766
//  * a constant inside an output-port concat (23.3.3)  -> UH0752
// and the legal look-alikes in `legal`, which must stay silent: `++r` on a
// real (vpiPreIncOp shares op code 63 with `edge`), an element of a real
// ARRAY, join_none in a function, return after a fork in a task, an
// all-lvalue output concat.
module sub(output [7:0] x); assign x = 8'h1; endmodule

module real_edge;
  real r;
  always @(edge r) $display("e");
endmodule

module real_select(output w);
  real a = 0.5;
  assign w = a[2];
endmodule

module fork_in_function;
  function int f(int v);
    fork
      $display("a");
    join_any
    return v;
  endfunction
endmodule

module return_in_fork;
  task t;
    fork
      #1;
      return;
    join_none
  endtask
endmodule

module output_concat_const;
  wire [3:0] y;
  sub s({4'hx, y});
endmodule

module legal(input clk, output real o);
  real r;
  real ra [4];
  wire [3:0] a, b;
  int q;
  initial begin r = 1.0; ++r; r++; end
  always_comb o = ra[2];
  function automatic int f(int v);
    fork
      $display("spawn");
    join_none
    return v + 1;
  endfunction
  task t; begin fork begin #1; end join; return; end endtask
  always @(posedge clk) q <= f(1);
  sub s({a, b});
endmodule

module top;
  real_edge u0();
  real_select u1();
  fork_in_function u2();
  return_in_fork u3();
  output_concat_const u4();
  legal u5(.clk(1'b0));
endmodule
