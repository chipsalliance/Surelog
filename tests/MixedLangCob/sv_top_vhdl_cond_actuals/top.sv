// MixedLangCob sv_top_vhdl_cond_actuals: a SystemVerilog top instantiating
// a VHDL entity twice, its generic MODE set from an SV parameter; inside,
// VHDL-2019 conditional expressions on MODE and on a port pick the actuals
// of a sub-entity's port map and a constant's value.  Each check_<n>
// output is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_cond_actuals
  #(parameter int M1 = 1)
  (input  logic [7:0] a, b,
   input  logic [3:0] p,
   input  logic       sel,
   output logic [7:0] y0_o,
   output logic       check_1, check_2, check_3);
  logic [7:0] y0, y1;
  logic [3:0] w0, w1, k0, k1;
  cond_wrap u0 (.a(a), .b(b), .p(p), .sel(sel), .y(y0), .w(w0), .k(k0));
  cond_wrap #(.MODE(M1)) u1 (.a(a), .b(b), .p(p), .sel(sel), .y(y1), .w(w1), .k(k1));
  assign y0_o = y0;
  assign check_1 = (y0 == {a[6:0], a[7]}) && (y1 == {b[6:0], b[7]});
  assign check_2 = (w0 == (sel ? ~p : p)) && (w1 == w0);
  assign check_3 = (k0 == 4'b0101) && (k1 == 4'b1010);
endmodule
