// MixedLangCob sv_top_vhdl_unconstrained: a SystemVerilog top binding a
// VHDL entity's unconstrained vector ports to a 12-bit and a 5-bit
// signal.  Each check_<n> output is 1 for every input value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE and proven by yosys on GHDL's synthesis of it.
module sv_top_vhdl_unconstrained (
  input  logic [11:0] d12,
  input  logic [4:0]  d5,
  output logic [11:0] q12,
  output logic [4:0]  q5,
  output logic check_1, check_2, check_3);
  logic [7:0] l12, l5;
  logic       m12, m5;
  uc_ent u12 (.d(d12), .q(q12), .len(l12), .msb(m12));
  uc_ent u5  (.d(d5),  .q(q5),  .len(l5),  .msb(m5));
  assign check_1 = (q12 == ~d12) && (q5 == ~d5);
  assign check_2 = (l12 == 8'd12) && (l5 == 8'd5);
  assign check_3 = (m12 == d12[11]) && (m5 == d5[4]);
endmodule
