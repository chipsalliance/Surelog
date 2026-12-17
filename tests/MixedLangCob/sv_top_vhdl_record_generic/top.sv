// MixedLangCob sv_top_vhdl_record_generic: a SystemVerilog top setting a
// VHDL entity's RECORD generic (a cfg_t from a VHDL package, imported in
// SV) with SV assignment patterns, plus one instance on the default.
// check_1 is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: Surelog keeps the VHDL default of the record generic
// CFG instead of the SV assignment-pattern override (#4648).
module sv_top_vhdl_record_generic
  import cfg_pkg::*;
  (input  logic [7:0] a,
   output logic [7:0] y1, y2, y3,
   output logic       check_1);
  xform #(.CFG('{sh: 3, inv: 1'b1})) u1 (.a(a), .y(y1));
  xform #(.CFG('{sh: 5, inv: 1'b0})) u2 (.a(a), .y(y2));
  xform u3 (.a(a), .y(y3));
  assign check_1 = y1 == ~{a[4:0], a[7:5]} && y2 == {a[2:0], a[7:3]} && y3 == a;
endmodule
