// MixedLangCob vhdl_top_sv_vhdl_pkg_ports: an SV module whose ports are
// typed by a VHDL package's enumeration (op_t) and record (pair_t),
// imported in SV.
module sv_alu
  import op_pkg::*;
  (input  op_t        op,
   input  pair_t      p,
   output logic [7:0] y,
   output op_t        op_o);
  always_comb
    case (op)
      OP_ADD:  y = p.a + p.b;
      OP_SUB:  y = p.a - p.b;
      OP_AND:  y = p.a & p.b;
      default: y = p.a ^ p.b;
    endcase
  assign op_o = op;
endmodule
