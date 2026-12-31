// An unsigned operand makes a comparison unsigned, at the width of the
// wider operand (IEEE 1800-2017 11.8.1); an unsized literal and a number
// are of 32 bits (5.7.1), a value of an integer type is of its type's
// width, zero-extended (11.8.2) (#5009).  Expected values (Verilator 5.054):
module dut(output [11:0] o, output [7:0] t);
  localparam P0 = ('hFFFFFFFF == -1);            // 1
  localparam P1 = (32'hFFFFFFFF == -1);          // 1
  localparam P2 = (4'b1111 == -1);               // 0
  localparam P3 = ('h1 < -1);                    // 1
  localparam P4 = ('hFFFFFFFF == 32'hFFFFFFFF);  // 1
  localparam P5 = ('d4294967295 == -1);          // 1
  localparam P6 = (-1 < 'h0);                    // 0
  localparam P7 = ('h1_0000_0000 == -1);         // 0
  localparam P8 = ('hFFFFFFFF > 2);              // 1
  localparam P9 = (8'hFF == -1);                 // 0
  localparam P10 = ('hFF == 255);                // 1
  localparam P11 = (-2 >= 'hFFFFFFFE);           // 1
  assign o = {P11,P10,P9,P8,P7,P6,P5,P4,P3,P2,P1,P0};  // 12'hD3B
  localparam longint L = -1;
  localparam int I = -1;
  localparam shortint S = -1;
  localparam integer N = -1;
  localparam Q0 = (32'hFFFFFFFF == L);           // 0, 64 bits
  localparam Q1 = ('hFFFFFFFF == I);             // 1
  localparam Q2 = (64'hFFFFFFFFFFFFFFFF == L);   // 1
  localparam Q3 = ('hFFFFFFFF == L);             // 0
  assign t[0] = Q0;
  assign t[1] = Q1;
  assign t[2] = Q2;
  assign t[3] = Q3;
  assign t[4] = (32'hFFFFFFFF == S);             // 0, 16'hFFFF zero-extended
  assign t[5] = (-4'sd1 == 8'hFF);               // 1
  assign t[6] = ('hFFFF == S);                   // 1
  assign t[7] = (32'hFFFFFFFF == N);             // 1
endmodule
