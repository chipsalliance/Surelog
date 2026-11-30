// LRM 18.5: a randc variable may not take a distribution (18.5.4), a soft
// constraint (18.5.14.1) or a solve-before order (18.5.10), and an `extern
// constraint` prototype needs an out-of-class body (18.5.1).  Class `bad`
// holds the four errors (sv-tests distribution_2, soft_constraints_2,
// variable_ordering_1, explicit_external_constraint_1); the rest is legal.
class bad;
  randc int b;
  rand bit o;
  constraint d { b dist {3 := 0, 10 := 5}; }
  constraint s { soft b > 4; }
  constraint v { solve o before b; }
  extern constraint missing;
endclass
package p;
  class pc;
    rand int x;
    extern constraint e;
  endclass
  constraint pc::e { x < 10; }
endpackage
class a;
  rand int r;
  randc bit [3:0] rc;
  rand bit b1;
  constraint c1 { r dist {3 := 1, 10 := 5}; }
  constraint c2 { soft r > 4; }
  constraint c3 { solve b1 before r; }
  constraint c4 { rc != 0; b1 -> rc < 5; }
  extern constraint c5;
endclass
constraint a::c5 { r < 100; }
module top; bad x; a i; p::pc j; endmodule
