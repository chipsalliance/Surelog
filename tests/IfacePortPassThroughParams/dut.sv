// An interface port passed on through modules that only forward it: the view
// under `c` is still the interface instance connected at the top (LRM 25.3),
// with its parameters, at any depth and through a modport (#4988).  The view
// used to keep the interface's defaults, and the generate-if read through it
// picked `g0` where the connected instance selects `g1`.
//   u1: top -> m -> c          (x: W=22, DLY=5)
//   u2: top -> m -> c          (y: defaults W=3, DLY=0)
//   u3: top -> n -> m -> c     (z: W=9, DLY=7)
//   u4: top -> mm -> cm, modport x.mp forwarded (x)
package p;
  typedef struct packed { int unsigned DLY; } hsk_t;
  typedef struct packed { hsk_t HSK; } cfg_t;
endpackage
interface bi #(parameter int W = 3, parameter p::cfg_t CFG = '{HSK: '{DLY: 0}});
  localparam int L = W * 2;
  logic [W-1:0] d;
  modport mp (input d);
endinterface
module c (bi b, input logic [31:0] i, output logic [31:0] o1, o2, o3, o4);
  assign o1 = b.W;
  assign o2 = b.L;
  assign o3 = $bits(b.d);
  if (b.CFG.HSK.DLY == 0) begin : g0
    assign o4 = i;
  end else begin : g1
    assign o4 = ~i;
  end
endmodule
module m (bi b, input logic [31:0] i, output logic [31:0] o1, o2, o3, o4);
  c u (.b(b), .i(i), .o1(o1), .o2(o2), .o3(o3), .o4(o4));
endmodule
module n (bi b, input logic [31:0] i, output logic [31:0] o1, o2, o3, o4);
  m u (.b(b), .i(i), .o1(o1), .o2(o2), .o3(o3), .o4(o4));
endmodule
module cm (bi.mp b, input logic [31:0] i, output logic [31:0] o1, o2, o3, o4);
  assign o1 = b.W;
  assign o2 = b.L;
  assign o3 = $bits(b.d);
  if (b.CFG.HSK.DLY == 0) begin : g0
    assign o4 = i;
  end else begin : g1
    assign o4 = ~i;
  end
endmodule
module mm (bi.mp b, input logic [31:0] i, output logic [31:0] o1, o2, o3, o4);
  cm u (.b(b), .i(i), .o1(o1), .o2(o2), .o3(o3), .o4(o4));
endmodule
module top (input logic [31:0] i,
            output logic [31:0] a1, a2, a3, a4, b1, b2, b3, b4,
            output logic [31:0] c1, c2, c3, c4, d1, d2, d3, d4);
  bi #(.W(22), .CFG('{HSK: '{DLY: 5}})) x ();
  bi y ();
  bi #(.W(9), .CFG('{HSK: '{DLY: 7}})) z ();
  m u1 (.b(x), .i(i), .o1(a1), .o2(a2), .o3(a3), .o4(a4));
  m u2 (.b(y), .i(i), .o1(b1), .o2(b2), .o3(b3), .o4(b4));
  n u3 (.b(z), .i(i), .o1(c1), .o2(c2), .o3(c3), .o4(c4));
  mm u4 (.b(x.mp), .i(i), .o1(d1), .o2(d2), .o3(d3), .o4(d4));
endmodule
