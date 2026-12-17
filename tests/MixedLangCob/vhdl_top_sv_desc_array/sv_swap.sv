// MixedLangCob vhdl_top_sv_desc_array: an SV module taking and returning
// the VHDL package's descending array type (lanes_t), imported in SV.
module sv_swap
  import lane_pkg::*;
  (input  lanes_t     a,
   output lanes_t     y,
   output logic [7:0] hi, lo);
  assign y[3] = a[0];
  assign y[2] = a[1];
  assign y[1] = a[2];
  assign y[0] = a[3];
  assign hi = a[3];
  assign lo = a[0];
endmodule
