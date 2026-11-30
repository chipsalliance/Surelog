// LRM 27.3: generate regions cannot nest (ivtest br_gh1117; slang, Verilator
// and Icarus reject it too).  The inner region in `nested` is one error;
// the sibling regions in `siblings` are legal and silent.
module nested;
  wire x, y;
  reg in;
  genvar i;
  generate
    for (i = 0; i < 1; i = i + 1) begin : g1
      assign x = in;
    end
    generate
      for (i = 0; i < 1; i = i + 1) begin : g2
        assign y = in;
      end
    endgenerate
  endgenerate
endmodule

module siblings;
  wire x, y;
  generate if (1) begin : a assign x = 1'b1; end endgenerate
  generate for (genvar j = 0; j < 2; j++) begin : b end endgenerate
  assign y = x;
endmodule
