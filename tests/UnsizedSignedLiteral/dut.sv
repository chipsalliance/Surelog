// An unsized based literal with the `s` marker is a 32-bit signed value
// (IEEE 1800-2017 5.7.1), sign-extended into a wider context (11.6, 11.8)
// (#5008).  Expected values (Verilator 5.054, slang):
module dut(output a, b, c, d, f, g, h,
           output signed [39:0] w, x, p, q, r, s, output [39:0] u);
  localparam PA = ('shFFFFFFFF == -1);         // 1
  localparam PB = ('shFFFFFFFF < 0);           // 1
  localparam signed [39:0] PE = 'sh80000000;   // 40'hFF80000000
  parameter PC = ('sh8 == 8);                  // 1
  parameter PD = (32'shFFFFFFFF == -1);        // 1, sized
  assign a = PA;
  assign b = PB;
  assign c = PC;
  assign d = PD;
  assign f = ('sd4294967295 == -1);            // 1
  assign g = ('sh80000000 + 1 < 0);            // 1
  assign h = ('shFFFFFFFF < 0);                // 1
  assign w = 'sh80000000;                      // 40'hFF80000000
  assign x = PE;                               // 40'hFF80000000
  assign p = 'sh8;                             // 40'h0000000008
  assign q = 32'sh80000000;                    // 40'hFF80000000, sized
  assign r = 'sh1_0000_0000;                   // 40'h0100000000, wider than 32 bits
  assign s = 'shX;                             // 40'hxxxxxxxxxx
  assign u = 'h80000000;                       // 40'h0080000000, unsigned
endmodule
