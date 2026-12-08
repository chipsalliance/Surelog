// An attribute instance on an ANSI port declaration must reach the port and
// its net, as it does for a non-ANSI declaration (pb) and an internal signal.
// Unannotated ports (`b`) and the module's own attribute must not pick it up.
(* top_attr *) module pa ((* mark_in *) input logic [3:0] a,
                          input logic [3:0] b,
                          (* mark_out = "x" *) output logic [3:0] y);
  (* mark_wire *) logic [3:0] t;
  assign t = a ^ b;
  assign y = t;
endmodule

module pb (c, z);
  (* mark_nin *) input [3:0] c;
  (* mark_nout *) output [3:0] z;
  assign z = c;
endmodule

interface ifc ((* mark_clk *) input logic clk);
  logic v;
endinterface
