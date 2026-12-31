// A concatenation or replication operand is self-determined, and a left
// shift's self-determined width is its left operand's (IEEE 1800-2017
// 11.6.1): `1'b1 << 8` is 1 bit wide, 0, inside a concatenation, and 256
// (9 bits kept) under a context-determined operator (#5025).  Expected
// values (Verilator 5.054), at b = 0:
module dut(input logic b, output logic [15:0] sig, cat, rep, fit, add);
  assign sig = {b, 1'b1 << 8};          // 16'h0000
  assign cat = {1'b1 << 8, 1'b0};       // 16'h0000
  assign rep = {b, {2{1'b1 << 8}}};     // 16'h0000
  assign fit = {b, 2'b01 << 1};         // 16'h0002
  assign add = b + (1'b1 << 8);         // 16'h0100
endmodule
