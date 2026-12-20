// MixedLangCob sv_top_vhdl_element_ports: a SystemVerilog top binding SV
// signals to a VHDL-2019 entity whose ports take their subtypes from an
// earlier port (`i : in a'index`, `e : out a'element`, `b : out a'subtype`,
// `c : out std_logic_vector(a'reverse_range)`).  Each check_<n> output is 1
// for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: the
// bit-selects c[0] and c[7] of the module-level ascending variable c,
// driven by the VHDL port, select the wrong bits (uhdm2rtlil #2335).
module sv_top_vhdl_element_ports
  (input  logic [7:0] a,
   input  logic [2:0] i,
   output logic       e_o,
   output logic       check_1, check_2, check_3);
  logic       e;
  logic [7:0] b;
  logic [0:7] c;
  elt_sel u (.a(a), .i(i), .e(e), .b(b), .c(c));
  assign e_o = e;
  assign check_1 = (e == a[i]);
  assign check_2 = (b == ~a);
  // c(0 to 7) holds a(k) at index k: c[k] == a[k] in SV, so c, read
  // left to right, is a reversed
  assign check_3 = (c[0] == a[0]) && (c[7] == a[7]) && (c == {<<{a}});
endmodule
