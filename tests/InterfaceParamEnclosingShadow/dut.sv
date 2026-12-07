// An interface instance's parameter must take its instantiation override, not
// the value of a same-named parameter of the enclosing module: `a_if` and
// `b_if` have CHANNELS = 1 (so `valid` is one bit), `c_if` the default 2.
interface bus_if #(parameter int W = 8, parameter int CHANNELS = 2) ();
  logic [CHANNELS-1:0] valid;
  logic [W-1:0]        data;
endinterface

module dut (input logic i, output logic o, output logic [1:0] p);
  localparam int CHANNELS = 3;
  bus_if #(8, 1)                 a_if ();
  bus_if #(.W(8), .CHANNELS(1))  b_if ();
  bus_if                         c_if ();
  assign a_if.valid = i;
  assign b_if.valid = a_if.valid;
  assign o          = b_if.valid;
  assign c_if.valid = {i, i};
  assign p          = c_if.valid;
endmodule
