// LRM 28.3.6: each terminal of an array of N gate instances is 1 bit (shared)
// or N bits (one per instance).  `bad2` and `bad3` are the two errors (ivtest
// gate_connect2); the shared, per-instance and unsized-literal forms are
// legal.
module top;
  reg  [1:0] in;
  wire [2:0] out;
  wire [3:0] o4;
  reg  [3:0] i4;
  buf ok1[0:0](out[0], 1);
  buf bad2[0:0](out[1], 2'b01);
  buf bad3[0:0](out[2], in[1:0]);
  buf ok4[3:0](o4, i4);
  buf okb[3:0](o4, in[0]);
endmodule
