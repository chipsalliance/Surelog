// A package VARIABLE imported by name (`import p1::word;`) whose type is a
// package typedef that is NOT imported.  The variable's type was looked up
// in the importing module and reported "Undefined type "word_t"", and every
// `word.low` / `word.high` member reference then failed to resolve (ivtest
// sv_package4).  The type belongs to the package that declares the variable.
package p1;
  typedef struct packed {
    logic [7:0] high;
    logic [7:0] low;
  } word_t;
  word_t word;
endpackage

module top(output logic [15:0] o);
  import p1::word;
  always_comb begin
    word.high = 8'hbb;
    word.low = 8'h66;
    o = word;
  end
endmodule
