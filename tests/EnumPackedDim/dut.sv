// An anonymous enum with packed dimensions (LRM A.2.2.1 data_type:
// `enum [base] { ... } { packed_dimension }`; ivtest array_packed).  The
// grammar had no packed_dimension after the closing brace, and once it did
// compileTypespec still dropped it: `ep3` was an 8-bit enum_var.  It is a
// packed_array_var of two enum elements, $bits(ep3) == 16 (read_slang: 16,
// w == 16'h3c3c).
module top(output logic [15:0] w, output logic [7:0] e);
  enum logic [7:0] { B = 8'h3c } [1:0] ep3;
  assign ep3[0] = B;
  assign ep3[1] = B;
  assign w = ep3;
  assign e = $bits(ep3);
endmodule
