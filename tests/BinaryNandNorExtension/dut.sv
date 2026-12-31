// `a ~& b` and `a ~| b` are not IEEE 1800: ~& and ~| are unary reduction
// operators only (IEEE 1800-2017 11.3, A.8.6 binary_operator). Icarus and
// Yosys accept the binary form, so Surelog warns (CP0390) and builds the
// standard ~(a & b) / ~(a | b): a vpiBitNegOp over a vpiBitAndOp /
// vpiBitOrOp, never a unary op with two operands (#5022).
module dut(input logic [3:0] a, b, output logic [3:0] y3, y4, p, q);
  localparam logic [3:0] P = 4'b1100 ~& 4'b1010;  // 4'b0111
  localparam logic [3:0] Q = 4'b1100 ~| 4'b1010;  // 4'b0001
  assign y3 = a ~& b;
  assign y4 = a ~| b;
  assign p = P;
  assign q = Q;
endmodule
