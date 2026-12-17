// MixedLangCob sv_top_vhdl_function_width: a SystemVerilog top
// instantiating a VHDL priority encoder whose index port is sized by a
// VHDL package function of the generic (log2ceil(N)), at N = 8, 5 and 16;
// the SV side sizes the same wires with $clog2.  Each check_<n> output is
// 1 for every input value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_function_width
  (input  logic [15:0] req,
   output logic [3:0]  idx16,
   output logic check_1, check_2, check_3);
  logic [$clog2(8)-1:0]  i8;
  logic [$clog2(5)-1:0]  i5;
  logic [$clog2(16)-1:0] i16;
  logic v8, v5, v16;
  prio_enc #(.N(8))  u8  (.req(req[7:0]),  .idx(i8),  .valid(v8));
  prio_enc #(.N(5))  u5  (.req(req[4:0]),  .idx(i5),  .valid(v5));
  prio_enc #(.N(16)) u16 (.req(req),       .idx(i16), .valid(v16));
  function automatic logic [4:0] top_bit(input logic [15:0] r, input int n);
    top_bit = '0;
    for (int i = 0; i < n; i++)
      if (r[i]) top_bit = {1'b1, 4'(i)};
  endfunction
  assign idx16 = i16;
  assign check_1 = ({v8, 1'b0, i8} == top_bit(req, 8));
  assign check_2 = ({v5, 1'b0, i5} == top_bit(req, 5));
  assign check_3 = ({v16, i16} == top_bit(req, 16));
endmodule
