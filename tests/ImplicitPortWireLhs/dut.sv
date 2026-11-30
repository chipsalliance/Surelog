// An ANSI output port with no type is a WIRE (LRM 23.2.2.3), so a
// procedural assignment to it is illegal (LRM 10.3, Table 10-1): `b` is the
// one error here (sv-tests clocking_block_signals_fail; Verilator
// PROCASSWIRE, slang).  Typed outputs are variables and stay silent:
// logic, reg, var, a typedef, integer, time, bit.
typedef logic [3:0] my_t;
module top(input clk, input a,
           output b,
           output logic c, output reg d, output var e, output my_t f,
           output integer g, output time h, output bit i);
  always_ff @(posedge clk) begin
    b <= a;
    c <= a; d <= a; e <= a; f <= {4{a}}; g <= a; h <= a; i <= a;
  end
endmodule
