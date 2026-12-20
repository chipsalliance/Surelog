// MixedLangCob sv_top_vhdl_boolean_vector: a SystemVerilog top binding SV
// `logic [0:3]` vectors to a VHDL entity's BOOLEAN_VECTOR(0 to 3) input and
// output ports: element i of the ascending VHDL vector is bit [i] of the
// ascending SV vector, TRUE is 1.  Each check_<n> output is 1 for every
// input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: check_2 is not proven on read_uhdm's netlist: the
// bit-selects of the module-level ascending variable r, driven by the VHDL
// port, select the wrong bits (uhdm2rtlil #2335).
module sv_top_vhdl_boolean_vector
  (input  logic [0:3] x, y,
   output logic       any_o,
   output logic       check_1, check_2, check_3);
  logic [0:3] z, r;
  logic       any;
  bvec u (.x(x), .y(y), .z(z), .r(r), .any(any));
  assign any_o = any;
  assign check_1 = (z == (x & y));
  assign check_2 = (r[0] == x[3]) && (r[1] == x[2]) && (r[2] == x[1]) && (r[3] == x[0]);
  assign check_3 = (any == |x);
endmodule
