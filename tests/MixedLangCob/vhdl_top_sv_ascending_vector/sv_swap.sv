// MixedLangCob vhdl_top_sv_ascending_vector: the SV module, with
// descending [7:0] ports.
module sv_swap (input  logic [7:0] a,
                output logic [7:0] y,
                output logic       msb, lsb);
  assign y   = {a[3:0], a[7:4]};
  assign msb = a[7];
  assign lsb = a[0];
endmodule
