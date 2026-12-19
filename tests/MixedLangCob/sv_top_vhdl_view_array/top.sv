// MixedLangCob sv_top_vhdl_view_array: a SystemVerilog top binding an SV
// signal of the VHDL package's ARRAY OF RECORDS type (lane_arr, imported in
// SV) to a VHDL entity's ARRAY MODE-VIEW port (`view (lane_master) of
// lane_arr`): SV drives each lane's ack, the VHDL entity each lane's req.
// Each check_<n> output is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
module sv_top_vhdl_view_array
  import lane_pkg::*;
  (input  logic [15:0] x,
   input  logic [3:0]  ack,
   output logic [3:0]  req0,
   output logic check_1, check_2, check_3);
  lane_arr bus;
  logic [2:0] n_ack;
  for (genvar i = 0; i < 4; i++) begin : g
    assign bus[i].ack = ack[i];
  end
  lane_src u (.x(x), .p(bus), .n_ack(n_ack));
  assign req0 = bus[0].req;
  assign check_1 = bus[0].req == (ack[0] ? x[3:0] : ~x[3:0])
                && bus[3].req == (ack[3] ? x[15:12] : ~x[15:12]);
  assign check_2 = bus[1].req == (ack[1] ? x[7:4] : ~x[7:4])
                && bus[2].req == (ack[2] ? x[11:8] : ~x[11:8]);
  assign check_3 = n_ack == ack[0] + ack[1] + ack[2] + ack[3];
endmodule
