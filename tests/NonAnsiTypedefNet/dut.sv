// A net of a typedef in a non-ANSI module (`module m();`, `module m(i);`)
// keeps its typespec in the module definition (#5017): `T x;` there parses
// as an interface port declaration.
package p;
  typedef logic [3:0] pt;
endpackage

interface ifc;
  logic q;
endinterface

module dut();
  typedef struct packed {
    logic a;
    logic b;
  } typedef_struct;
  typedef_struct c;
  assign c = 2'b10;
endmodule

module dut2(i);
  ifc i;
  typedef enum logic [1:0] {A, B} et;
  typedef logic [2:0] vt;
  et e;
  vt v;
  p::pt pp;
  assign v = 3'b101;
endmodule

module top;
  ifc u();
  dut d1();
  dut2 d2(u);
endmodule
