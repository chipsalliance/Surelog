// MixedLangCob sv_top_vhdl_generics: a SystemVerilog top instantiating a
// VHDL entity twice, once overriding every generic (integer, boolean from
// a 1-bit value, string, std_logic_vector) and once with the defaults.
// Each check_<n> output is 1 for every input value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE and proven by yosys on GHDL's synthesis of it.
// EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist,
// because of a read_uhdm defect (S'length and S(S'left) of a string generic are not
// evaluated).
module sv_top_vhdl_generics (
  input  logic [7:0] x,
  output logic [7:0] y1, y2,
  output logic check_1, check_2, check_3, check_4, check_5);
  logic       b1, b2;
  logic [7:0] l1, c1, l2, c2;
  logic [3:0] v1, v2;
  gen_ent #(.N(5), .B(1'b1), .S("xyz"), .V(4'b1010))
    u_set (.x(x), .y(y1), .b_o(b1), .s_len(l1), .s_c(c1), .v_o(v1));
  gen_ent u_def (.x(x), .y(y2), .b_o(b2), .s_len(l2), .s_c(c2), .v_o(v2));
  assign check_1 = (y1 == 8'(x + 8'd5)) && (y2 == 8'(x + 8'd1));
  assign check_2 = (b1 == 1'b1) && (b2 == 1'b0);
  assign check_3 = (l1 == 8'd3) && (c1 == 8'd120) && (l2 == 8'd2) && (c2 == 8'd97);
  assign check_4 = (v1 == 4'b1010) && (v2 == 4'b0000);
  assign check_5 = (y1 - y2) == 8'd4;
endmodule
