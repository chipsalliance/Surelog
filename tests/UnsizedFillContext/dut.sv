// Surelog #4950: an unbased unsized fill literal ('0, '1) takes the width of
// its context (LRM 5.7.1, 11.6.1).  With -elabuhdm, the '1 of y1 folded to
// 0.  Expected values: Verilator 5.032, Yosys read_verilog and read_slang
// agree on every output.
module top(input logic f, input logic v, input logic b, input logic [7:0] x,
         input logic [3:0] n, input logic [8:0] w,
         output logic [7:0] y1, output logic [7:0] y2, output logic [7:0] y3,
         output logic [7:0] y4, output logic [7:0] y5, output logic [7:0] y6,
         output logic [7:0] y7, output logic [7:0] y8, output logic [7:0] y9,
         output logic [7:0] y10, output logic [7:0] y11, output logic [7:0] y12,
         output logic [7:0] y13, output logic y14, output logic y15, output logic [7:0] y16,
         output logic [7:0] y17, output logic [7:0] y18, output logic [7:0] y19,
         output logic [7:0] y20, output logic [7:0] y21, output logic [7:0] y22,
         output logic y23, output logic y24, output logic y25, output logic y26,
         output logic y27);
  assign y1 = f ? '1 : v ? x : '0;       // the issue
  assign y2 = f ? '1 : x;
  assign y3 = f ? '1 : b;                // '1 takes the 8-bit context
  assign y4 = f ? x : '1;
  assign y5 = f ? '1 : v ? '1 : x;
  assign y6 = f ? '0 : v ? x : '1;
  assign y7 = f ? '1 : n;                // 4-bit arm, 8-bit context
  assign y8 = f ? '1 : {v, n[2:0]};
  assign y9 = x & (f ? '1 : n);
  assign y10 = f ? (v ? '1 : n) : x;
  assign y11 = (f ? '1 : v) ? x : n;      // '1 under a condition
  assign y12 = '1 + n;                   // 8-bit context: 255 + n
  assign y13 = '1 & (x + n);
  assign y14 = (x == '1);
  assign y15 = ((x + n) == '1);          // compared at 8 bits
  assign y16 = '1 ^ (f ? x : n);
  assign y17 = '1 >> n;                  // 8 bits of ones, shifted
  assign y18 = ('1 << 3) + 1;
  assign y19 = ~'0 & x;
  assign y20 = -'1;                      // 8'h01
  assign y21 = '1 * n;
  assign y22 = x << '1;                  // self-determined amount: 1
  assign y23 = ('1 == n);                // a comparison: max of the operands
  assign y24 = ('1 == w);
  assign y25 = ((x + w) == '1);          // compared at 9 bits
  assign y26 = (w < '1);
  assign y27 = ({n, x} != '1);
endmodule
