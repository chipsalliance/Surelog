// A continuous assignment to an input VARIABLE (`input var logic`) inside
// its module is illegal (LRM 6.5, 23.3.3.2): error EL0564, for a whole
// variable, a bit, a part select and a concatenation member, in ANSI and
// non-ANSI headers (chipsalliance/Surelog#4722).  An input NET may have an
// internal driver: warning EL0565, whether declared `wire`, `wire logic` or
// `logic` alone (a net, LRM 23.2.2.3).
module input_var(input var logic rx);
  assign rx = 1'b1;
endmodule

module var_bit(input var logic [1:0] rx);
  assign rx[0] = 1'b1;
endmodule

module var_part(input var logic [1:0] rx);
  assign rx[1:0] = 2'b11;
endmodule

module var_concat(input var logic rx, output wire y);
  assign {rx, y} = 2'b10;
endmodule

module nonansi(rx);
  input rx;
  var logic rx;
  assign rx = 1'b1;
endmodule

module input_wire(input wire rx);
  assign rx = 1'b1;
endmodule

module wire_logic(input wire logic rx);
  assign rx = 1'b1;
endmodule

module input_logic(input logic rx);
  assign rx = 1'b1;
endmodule

// Controls: an output variable, an index read in an lvalue, and a
// generate-scope net that shadows the input variable.
module controls(output var logic o, input var logic [1:0] i,
                output wire [3:0] y, input var logic s);
  assign o = 1'b1;
  assign y[1] = i[0];
  if (1) begin : g
    wire s;
    assign s = 1'b1;
  end
endmodule

module top(input wire a, output wire y1, output var logic o,
           output wire [3:0] y2);
  logic [1:0] b;
  input_var u1(.rx(a));
  var_bit u2(.rx(b));
  var_part u3(.rx(b));
  var_concat u4(.rx(a), .y(y1));
  nonansi u5(.rx(a));
  input_wire u6(.rx(a));
  wire_logic u7(.rx(a));
  input_logic u8(.rx(a));
  controls u9(.o(o), .i(b), .y(y2), .s(a));
endmodule
