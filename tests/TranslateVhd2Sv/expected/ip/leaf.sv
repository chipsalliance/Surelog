// Translated from VHDL by Surelog -vhd2sv: ip/leaf.vhd

module leaf #(
  parameter int W = 4,
  parameter int K = 1
) (
  input logic [(W - 1):0] a,
  output logic [(W - 1):0] y
);
  assign y = $unsigned((W)'(($unsigned(a) + K)));
endmodule
