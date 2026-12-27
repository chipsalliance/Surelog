// -checkfolded: one module per kind of what a module definition may not
// hold that its elaborated instances hold.
module arr(input logic [1:0] i, output logic [1:0] o);
  logic [1:0] mem [4];  // unpacked dimension
  assign mem[0] = i;
  assign o = mem[0];
endmodule

module nda(input logic i, output logic o);
  wire t = i;  // net declaration assignment
  assign o = t;
endmodule

module vinit(input logic i, output logic o);
  logic r = 1'b0;  // variable initializer
  assign o = i ^ r;
endmodule

module sgn(input logic signed [3:0] i, output logic signed [3:0] o);
  logic signed [3:0] s;  // signedness
  assign s = i;
  assign o = s;
endmodule

module prim(input logic a, input logic b, output logic o);
  and g (o, a, b);  // primitive
endmodule

module child #(parameter int W = 2) (input logic [W-1:0] i,
                                     output logic [W-1:0] o);
  assign o = i;
endmodule

module ovr(input logic [3:0] i, output logic [3:0] o);
  child #(.W(4)) c (.i(i), .o(o));  // parameter override: the definition holds it
endmodule

module marr(input logic [1:0] i, output logic [1:0] o);
  child #(.W(1)) c[1:0] (.i(i), .o(o));  // instance array
endmodule

module unb(input logic i, output logic o);
  child #(.W(1)) c (.i(i), .o());
  assign o = c.o;  // unbound reference
endmodule

module pinit(i, o);
  input i;
  output o;
  reg o = 1'b0;  // port initial value
endmodule

module ugen #(parameter int N = 2) (input logic [N-1:0] i,
                                    output logic [N-1:0] o);
  if (N > 1) begin : g
    assign o = i;  // unbound references in a generate scope
  end
endmodule

module uparam #(parameter int N = 2) (input logic [3:0] i, output logic o);
  assign o = i[N];  // unbound reference to a parameter
endmodule

module top(input logic [3:0] i, output logic [3:0] o);
  arr u0 (.i(i[1:0]), .o(o[1:0]));
  nda u1 (.i(i[0]), .o());
  vinit u2 (.i(i[0]), .o());
  sgn u3 (.i(i), .o());
  prim u4 (.a(i[0]), .b(i[1]), .o());
  ovr u5 (.i(i), .o());
  marr u6 (.i(i[1:0]), .o());
  unb u7 (.i(i[0]), .o());
  pinit u8 (.i(i[0]), .o());
  ugen u9 (.i(i[1:0]), .o());
  uparam u10 (.i(i), .o());
endmodule
