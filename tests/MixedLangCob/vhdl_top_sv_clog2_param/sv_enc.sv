// MixedLangCob vhdl_top_sv_clog2_param: an SV one-hot encoder whose
// output width is $clog2 of its parameter.
module sv_enc #(parameter int N = 8)
  (input  logic [N-1:0]         onehot,
   output logic [$clog2(N)-1:0] idx,
   output logic                 any);
  always_comb begin
    idx = '0;
    for (int i = 0; i < N; i++)
      if (onehot[i]) idx = i[$clog2(N)-1:0];
  end
  assign any = |onehot;
endmodule
