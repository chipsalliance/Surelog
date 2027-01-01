// An untyped parameter takes the type of its final value (LRM 6.20.2), and
// an unbased unsized decimal such as 5 is a signed 32-bit integer (5.7.1):
// A - B is -2, not 32'hFFFFFFFE, and A - B + 2 is 0.  An explicit
// `int unsigned` stays unsigned.
module c #(parameter A = 3, parameter B = 3,
           parameter int unsigned UA = 3, parameter int unsigned UB = 3)
  (output [7:0] s1, s2, s3, s4, s5, u1);
  if (1) begin : g
    assign s1 = 8'h5a << (A - B + 2);    // 8'h5a
    assign s2 = {7'b0, (A - B + 2) == 0}; // 1
    assign s3 = {7'b0, (A - B) < 0};      // 1
    assign s4 = 8'h5a >> (A - B + 3);    // 8'h2d
    assign s5 = {7'b0, |(A - B + 2)};     // 0
    assign u1 = {7'b0, (UA - UB) < 0};    // 0: unsigned
  end
endmodule

module top(output [7:0] s1, s2, s3, s4, s5, u1);
  c #(.A(5), .B(7), .UA(5), .UB(7)) u(.*);
endmodule
