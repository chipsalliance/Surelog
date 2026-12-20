// MixedLangCob sv_top_vhdl_view_slice: a SystemVerilog top binding SLICES
// of an SV unpacked array of the VHDL record type (slot_t, imported in SV)
// -- s[0:1] and s[2:4] -- to a VHDL entity's ARRAY MODE-VIEW port of an
// UNCONSTRAINED array type (`view (slot_v) of slot_arr`), the entity taking
// each slice's length.  SV drives each slot's d, the VHDL entity its q.
// Each check_<n> output is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: Surelog reports slot_rot's `for i in p'range
// generate`, the port's actual a slice of an array of records, as UH0701
// Unsupported statement and drops it (Surelog #4758).
module sv_top_vhdl_view_slice
  import slot_pkg::*;
  (input  logic [19:0] x,
   output logic check_1, check_2, check_3);
  slot_t s [0:4];
  logic [3:0] n1, n2;
  for (genvar i = 0; i < 5; i++) begin : g
    assign s[i].d = x[4 * i +: 4];
  end
  slot_rot #(.STEP(1)) u1 (.p(s[0:1]), .n(n1));
  slot_rot #(.STEP(5)) u2 (.p(s[2:4]), .n(n2));
  assign check_1 = s[0].q == x[3:0] + 4'd1 && s[1].q == x[7:4] + 4'd1;
  assign check_2 = s[2].q == x[11:8] + 4'd5 && s[3].q == x[15:12] + 4'd5
                && s[4].q == x[19:16] + 4'd5;
  assign check_3 = n1 == 4'd2 && n2 == 4'd3;
endmodule
