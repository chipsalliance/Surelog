// MixedLangCob sv_gen_vhdl_instances: a SystemVerilog for-generate whose
// body holds an if-generate choosing between two VHDL entities by the
// genvar's parity, each with its generic set from the genvar, plus a
// case-generate on a parameter.  Each check_<n> output is 1 for every
// input value.
// Oracle: golden.vhd, the same top in VHDL, run under nvc (--std=2019)
// with every check TRUE and proven by yosys on GHDL's synthesis of it.
module sv_gen_vhdl_instances #(parameter int SEL = 1) (
  input  logic [7:0] x,
  output logic [3:0][7:0] y,
  output logic [7:0] z,
  output logic check_1, check_2, check_3);
  for (genvar i = 0; i < 4; i++) begin : g
    if (i % 2 == 0) begin : ev
      add_k #(.K(i + 1)) u (.x(x), .y(y[i]));
    end else begin : od
      xor_k #(.K(i)) u (.x(x), .y(y[i]));
    end
  end
  case (SEL)
    0: begin : c0 add_k #(.K(10)) u (.x(x), .y(z)); end
    default: begin : cd xor_k #(.K(7)) u (.x(x), .y(z)); end
  endcase
  assign check_1 = (y[0] == 8'(x + 8'd1)) && (y[2] == 8'(x + 8'd3));
  assign check_2 = (y[1] == (x ^ 8'h02)) && (y[3] == (x ^ 8'h08));
  assign check_3 = (z == (x ^ 8'h80));
endmodule
