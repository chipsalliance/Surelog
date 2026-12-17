// MixedLangCob sv_top_vhdl_scalar_types: a SystemVerilog top binding SV
// bit / int / logic signals to VHDL boolean, natural, positive, bit and
// std_ulogic ports, and reading an array of VHDL records (typ_pkg.pair_arr)
// through the VHDL package imported in SV.  check_1 is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL on uhdm2rtlil's read_uhdm: the ascending array of
// records crosses the port with its elements in opposite order on the two
// sides (a read_uhdm defect, not Surelog's).
module sv_top_vhdl_scalar_types
  import typ_pkg::*;
  (input  logic       en,
   input  logic [7:0] n,
   input  logic [7:0] p,
   input  logic       b, u,
   output logic       gt, both,
   output logic       check_1);
  pair_arr prs;
  logic [7:0] pp;
  assign pp = (p == 8'd0) ? 8'd1 : p;   // positive: never 0
  typ_ent i_typ (.en(en), .n(int'(n)), .p(int'(pp)), .b(b), .u(u),
                 .gt(gt), .both(both), .prs(prs));
  assign check_1 = gt == (en && n > pp) && both == (b & u)
                   && prs[0].lo == n && prs[0].hi == pp
                   && prs[1].lo == (en ? pp : 0) && prs[1].hi == (en ? n : 0);
endmodule
