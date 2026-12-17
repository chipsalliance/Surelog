// MixedLangCob sv_top_vhdl_two_libraries: a SystemVerilog top over a VHDL
// work entity that instantiates two different entities of the same name
// `core`, analyzed into the libraries liba (--work=liba) and libb
// (--work=libb).  check_1 is 1 for every input value.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with the same library assignment and every check TRUE.
module sv_top_vhdl_two_libraries (
  input  logic [7:0] a, b,
  output logic [7:0] s, x,
  output logic check_1);
  pair u (.a(a), .b(b), .s(s), .x(x));
  assign check_1 = s == 8'(a + b) && x == (a ^ b);
endmodule
