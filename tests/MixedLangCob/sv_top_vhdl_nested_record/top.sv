// MixedLangCob sv_top_vhdl_nested_record: a SystemVerilog top importing a
// VHDL package whose record nests another record and an array, binding
// packed structs of it to a VHDL entity's ports and reading the nested
// fields back.  Each check_<n> output is 1 for every input value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_nested_record
  import hdr_pkg::*;
  (input  logic [1:0] kind,
   input  logic [3:0] ahi, alo,
   input  logic [7:0] d0, d1,
   output logic [7:0] r0,
   output logic check_1, check_2, check_3);
  hdr_t h, r;
  assign h.kind    = kind;
  assign h.addr.hi = ahi;
  assign h.addr.lo = alo;
  assign h.data[0] = d0;
  assign h.data[1] = d1;
  hdr_ent u (.h(h), .r(r));
  assign r0 = r.data[0];
  assign check_1 = (r.kind == ~kind);
  assign check_2 = (r.addr.hi == alo) && (r.addr.lo == ahi);
  assign check_3 = (r.data[1] == d0) && (r.data[0] == (d1 ^ {ahi, alo}));
endmodule
