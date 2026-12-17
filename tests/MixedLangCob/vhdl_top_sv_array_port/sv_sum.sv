// MixedLangCob vhdl_top_sv_array_port: an SV module whose input port is
// a VHDL array type (array (0 to 3) of a byte subtype) imported from the
// VHDL package.
module sv_sum
  import arr_pkg::*;
  (input  word_arr    w,
   output logic [7:0] first, last,
   output logic [9:0] sum);
  assign first = w[0];
  assign last  = w[3];
  assign sum   = 10'(w[0]) + 10'(w[1]) + 10'(w[2]) + 10'(w[3]);
endmodule
