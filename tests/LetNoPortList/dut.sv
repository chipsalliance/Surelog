// A `let` declaration with no port list (`let LOCK = 1;`) in a module:
// compileLetDeclaration dereferenced the null formal list and segfaulted
// (hdlconvertor std2017 p612).
module top(output logic [3:0] o);
  let LOCK = 1;
  let UNLOCK = 2;
  let BOTH = (LOCK | UNLOCK);
  assign o = BOTH;
endmodule
