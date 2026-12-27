// TranslateVhd2Sv: a SystemVerilog file, already in the target language,
// copied byte for byte.
module parity #(parameter int W = 8) (input logic [W-1:0] d, output logic p);
  assign p = ^d;
endmodule
