// -driversloads (chipsalliance/UHDM#1101): the vpiDriver / vpiLoad of each
// net and variable appear in the -d uhdm dump: continuous assignments, ports
// of top and of the child instance (in, out, inout), a gate's terminals,
// a nonblocking assignment, the if / case / event control that read a
// signal, a $display argument, a structure member (s.f is recorded on s).
module child(input logic ci, output logic co, inout wire cio);
  assign co = ~ci;
endmodule
module top(input logic clk, input logic [3:0] i, output logic o, inout wire io);
  wire a, c;
  wire [3:0] b;
  logic q;
  int k;
  typedef struct packed { logic f; logic g; } s_t;
  s_t s;
  assign b = i;
  assign s.f = a;
  child u(.ci(a), .co(c), .cio(io));
  and g1(o, a, c);
  always_ff @(posedge clk) if (c) q <= b[k];
  always_comb begin
    k = 0;
    case (s.g) 1'b0: k = 1; default: k = 2; endcase
    $display("%d", k);
  end
endmodule
