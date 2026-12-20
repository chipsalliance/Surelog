// MixedLangCob sv_top_vhdl_view_buffer: a SystemVerilog top binding an SV
// signal of the VHDL package's record type (acc_t, imported in SV) to a
// VHDL-2019 MODE-VIEW port whose view has BUFFER elements: SV drives the
// `in` element and reads the `buffer` and `out` elements.  Each check_<n>
// output is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_view_buffer
  import acc_pkg::*;
  (input  logic [3:0] d,
   output logic [5:0] sum_o,
   output logic       check_1, check_2, check_3);
  acc_t s;
  assign s.d = d;
  acc_core u (.p(s));
  assign sum_o = s.sum;
  assign check_1 = (s.cnt == {d, 1'b0});
  assign check_2 = (s.flag == d[3]);
  assign check_3 = (s.sum == 6'({1'b0, d, 1'b0} + d[3]));
endmodule
