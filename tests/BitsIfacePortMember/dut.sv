// $bits of a member of an INTERFACE PORT folds with the parameters of the
// interface instance the port is bound to: directly, through modules that
// pass the port down, and through an element of an interface array inside a
// generate loop.  An inner instance of the same interface type whose
// parameter is built on that $bits must fold too (it used to stay a raw
// $bits call that downstream tools evaluated in the wrong scope).
interface bus_if #(parameter int DATA_W = 8, parameter int KEEP_W = 1) (input logic clk);
  logic [DATA_W-1:0] tdata;
  logic [KEEP_W-1:0] tkeep;
  modport s (input clk, input tdata, input tkeep);
  modport m (input clk, output tdata, output tkeep);
endinterface

module adapter (bus_if.s s_bus, bus_if.m m_bus);
  localparam int S_KEEP = $bits(s_bus.tkeep);
  localparam int M_KEEP = $bits(m_bus.tkeep);
  localparam int KEEP_WIDTH = (M_KEEP > S_KEEP) ? M_KEEP : S_KEEP;
  bus_if #(.DATA_W($bits(s_bus.tdata)), .KEEP_W(KEEP_WIDTH)) inner (.clk(s_bus.clk));
  assign inner.tdata = s_bus.tdata;
  assign inner.tkeep = s_bus.tkeep;
  assign m_bus.tdata = inner.tdata;
  assign m_bus.tkeep = inner.tkeep;
endmodule

module fifo (bus_if.s s_axis, output logic [31:0] w);
  localparam int DATA_WIDTH = $bits(s_axis.tdata);
  assign w = DATA_WIDTH;
endmodule
module mid (bus_if.s inp, output logic [31:0] w);
  fifo u_fifo (.s_axis(inp), .w(w));
endmodule

module dut (input logic clk, output logic [31:0] w0, w1, w2);
  bus_if #(.DATA_W(32), .KEEP_W(4)) a (.clk(clk));
  bus_if #(.DATA_W(32), .KEEP_W(4)) b (.clk(clk));
  adapter u_ad (.s_bus(a), .m_bus(b));
  bus_if #(.DATA_W(128), .KEEP_W(16)) muxed (.clk(clk));
  mid u_mid (.inp(muxed), .w(w0));
  bus_if #(.DATA_W(64), .KEEP_W(8)) link [2] (.clk(clk));
  for (genvar k = 0; k < 2; k++) begin : g_pipe
    fifo u_f (.s_axis(link[k]), .w(k == 0 ? w1 : w2));
  end
endmodule
