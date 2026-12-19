// MixedLangCob sv_top_vhdl_cond_analysis: a SystemVerilog top instantiating
// a VHDL-2019 entity whose generics, ports and architecture come from
// CONDITIONAL ANALYSIS branches (`if VHDL_VERSION >= "2019", `if TOOL_TYPE =
// "SYNTHESIS" / `else), and whose lists end with VHDL-2019's trailing
// semicolons: one instance at the defaults, one with W and SEED set.  Each
// check_<n> output is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019,
// the simulation branches) with every check TRUE.
module sv_top_vhdl_cond_analysis
  (input  logic [7:0] d,
   output logic [7:0] h8,
   output logic check_1, check_2, check_3, check_4);
  logic p8, p4;
  logic [3:0] h4;
  parity_mix                    u8 (.d(d), .p(p8), .h(h8));
  parity_mix #(.SEED(2), .W(4)) u4 (.d(d[7:4]), .p(p4), .h(h4));
  assign check_1 = (p8 == ^d);
  assign check_2 = (p4 == ^d[7:4]);
  assign check_3 = (h8 == ({d[2:0], d[7:3]} ^ 8'd5));
  assign check_4 = (h4 == ({d[5:4], d[7:6]} ^ 4'd2));
endmodule
