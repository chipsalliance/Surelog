// $bits of an interface port member declared over a TYPE PARAMETER of the
// interface (`user_t u;`), reached through a pass-through port: the
// member is measured at the bound instance's override (7 bits), not
// the interface's default `logic`.
interface bif #(parameter int W = 8, parameter type user_t = logic) (input logic clk);
  logic [W-1:0] d; user_t u;
  modport s (input d, input u);
  modport m (output d, output u);
endinterface
module fifo #(parameter int DEPTH = 4) (bif.s s_axis, output logic [31:0] uw, output logic [31:0] dw);
  localparam int USER_WIDTH = $bits(s_axis.u);
  localparam int DW = $bits(s_axis.d);
  assign uw = USER_WIDTH;
  assign dw = DW;
endmodule
module mid (bif.s inp, output logic [31:0] uw, dw);
  fifo #(.DEPTH(8)) u_fifo (.s_axis(inp), .uw(uw), .dw(dw));
endmodule
module dut (input logic clk, output logic [31:0] uw, dw);
  typedef struct packed { logic a; logic [5:0] b; } tu_t;
  bif #(.W(16), .user_t(tu_t)) b (.clk(clk));
  mid u_mid (.inp(b), .uw(uw), .dw(dw));
endmodule
