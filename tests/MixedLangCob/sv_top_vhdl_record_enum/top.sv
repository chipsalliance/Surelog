// MixedLangCob sv_top_vhdl_record_enum: a SystemVerilog top importing a
// VHDL package, connecting a packed struct of its record type and a
// variable of its enumeration to a VHDL entity's ports.  Each check_<n>
// output is 1 for every input value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE and proven by yosys on GHDL's synthesis of it.
module sv_top_vhdl_record_enum
  import pkt_pkg::*;
  (input  logic [3:0] a,
   input  logic       b,
   input  logic [1:0] s,
   output logic [3:0] qa,
   output logic       qb,
   output logic check_1, check_2, check_3);
  pkt_t   p, q;
  state_t st, nst;
  assign p.a = a;
  assign p.b = b;
  assign st  = (s == 2'd1) ? RUN : (s == 2'd2) ? DONE : IDLE;
  rec_ent u (.p(p), .st(st), .q(q), .nst(nst));
  assign qa = q.a;
  assign qb = q.b;
  assign check_1 = (q.a == ~a);
  assign check_2 = (q.b == (b ^ a[0]));
  assign check_3 = (st == IDLE) ? (nst == RUN) :
                   (st == RUN)  ? (nst == DONE) : (nst == IDLE);
endmodule
