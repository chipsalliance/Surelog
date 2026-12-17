// MixedLangCob sv_top_vhdl_mode_view: a SystemVerilog top binding SV
// signals of the VHDL package's record type (bus_t, imported in SV) to a
// VHDL entity's MODE-VIEW ports: each record port has elements of both
// directions.  check_1 is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_mode_view
  import bus_pkg::*;
  (input  logic       req, ack,
   input  logic [7:0] data,
   output logic [7:0] data_o,
   output logic       check_1);
  bus_t s, m;
  assign s.req  = req;
  assign s.data = data;
  assign m.ack  = ack;
  bus_ent u (.s(s), .m(m));
  assign data_o = m.data;
  assign check_1 = m.req == req && m.data == 8'(data + 1) && s.ack == ack;
endmodule
