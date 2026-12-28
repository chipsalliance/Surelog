// A call whose argument is not constant, as a member of an assignment
// pattern, stays a call: its body $signed({op.imm}) names the callee's formal
// op, which is not the caller's op (#4948).
package p;
typedef struct packed { logic [11:0] imm; logic [19:0] rest; } i_t;
typedef union packed { i_t i; logic [31:0] raw; } op_t;
typedef logic signed [31:0] w_t;
typedef struct packed { w_t i; w_t l; } imm_t;
function w_t imm_i_f (i_t op);
  imm_i_f = $signed({op.imm});
endfunction
function imm_t imm_f (op_t op);
  imm_f = '{ i: imm_i_f(op), l: imm_i_f(op) };
endfunction
function w_t plain_f (op_t op);
  plain_f = imm_i_f(op);
endfunction
endpackage
module top(input p::op_t i, output p::imm_t o, output p::w_t w);
  assign o = p::imm_f(i);
  assign w = p::plain_f(i);
endmodule
