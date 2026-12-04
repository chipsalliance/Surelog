// A member select on an element of an array task/function formal
// (`ops[i].valid` with `input op_t [3:0] ops`) selects a member of the
// ELEMENT type: not an unresolved hierarchical reference
// (sv-tests RSD Pipeline/DecodeStage.sv ProcessSerializeNextInsn).
package P;
  typedef struct packed { logic valid; logic ser; } op_t;
endpackage
module top import P::*; (input op_t [3:0] in, output op_t [3:0] out);
  function automatic void f(input op_t [3:0] ops, output op_t [3:0] mops);
    for (int i = 0; i < 4; i++) mops[i] = ops[i];
    for (int i = 0; i < 4; i++)
      if (ops[i].valid) mops[i].ser = 1'b1;
  endfunction
  always_comb f(in, out);
endmodule
