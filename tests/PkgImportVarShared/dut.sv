// A package's variable, imported at file scope and in a module, is the
// package's: no module or interface holds a copy of it, and each reference
// binds to it (#4996).  A package importing another package does not copy
// its variables either.
package pkg;
  logic [7:0] shared;
  int unsigned seed = 5;
endpackage
package p1;
  int a = 3;
endpackage
package p2;
  import p1::*;
  int b = 4;
  function automatic int f();
    return a + b;
  endfunction
endpackage
import pkg::*;
interface ifc;
  logic x;
endinterface
module wr (input logic [7:0] d);
  assign shared = d;
endmodule
module rd (output logic [7:0] q, output int unsigned s);
  ifc u ();
  assign q = shared;
  assign s = seed;
endmodule
module top (input logic [7:0] d, output logic [7:0] q, output int unsigned s,
            output int o, output int o2);
  import p2::*;
  wr u_wr (.d(d));
  rd u_rd (.q(q), .s(s));
  assign o = b;
  assign o2 = f();
endmodule
