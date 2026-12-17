// MixedLangCob vhdl_uses_sv_package: a SystemVerilog top instantiating a
// VHDL entity whose port width and logic come from a SystemVerilog
// package the entity uses.  Each check_<n> output is 1 for every input
// value.
// Oracle: golden.vhd, the package and the top written in VHDL, run under
// nvc (--std=2019) with every check TRUE and proven by yosys on GHDL's
// synthesis of it.
module vhdl_uses_sv_package
  import sv_pkg::*;
  (input  logic [W-1:0] d,
   output word_t q,
   output logic check_1, check_2);
  logic       p;
  logic [7:0] wd;
  par_ent u (.d(d), .p(p), .wd(wd));
  assign q.data = d;
  assign q.par  = p;
  assign check_1 = (p == ^d);
  assign check_2 = (wd == 8'd6) && ($bits(q) == 7);
endmodule
