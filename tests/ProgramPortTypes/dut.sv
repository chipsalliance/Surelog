// A program's ANSI port declarations must carry their types and its
// continuous assignments must reach the UHDM model (LRM 24.3): the ports were
// written with no typespec (`input logic [7:0] a` read as 1 bit) and the
// `assign` statements were compiled and then dropped.
program dut(input logic [7:0] a, b, output logic [7:0] y, output int k);
  assign y = a + b;
  assign k = 32'd7;
endprogram
