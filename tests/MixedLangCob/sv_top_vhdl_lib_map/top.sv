// MixedLangCob sv_top_vhdl_lib_map: a SystemVerilog top over a VHDL work
// entity that instantiates an entity of the library mylib, the library
// given by a library map file (Surelog -map lib.map).  check_1 is 1 for
// every input value.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019,
// mylib/sat.vhd analyzed into mylib) with every check TRUE.
module sv_top_vhdl_lib_map (
  input  logic [7:0] a, b,
  output logic [7:0] y,
  output logic check_1);
  wrap u (.a(a), .b(b), .y(y));
  logic [8:0] s;
  assign s = a + b;
  assign check_1 = y == ((s > 9'd150) ? 8'd150 : s[7:0]);
endmodule
