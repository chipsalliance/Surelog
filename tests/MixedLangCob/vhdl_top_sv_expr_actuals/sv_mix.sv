// MixedLangCob vhdl_top_sv_expr_actuals: the SV module.  y is the sum of a
// and b, shifted left when c is set; p is the parity of a.
module sv_mix
  (input  logic [3:0] a,
   input  logic [3:0] b,
   input  logic       c,
   output logic [7:0] y,
   output logic       p);
  logic [4:0] s;
  assign s = a + b;
  assign y = c ? {3'b000, s} << 1 : {4'h0, s[3:0]};
  assign p = ^a;
endmodule
