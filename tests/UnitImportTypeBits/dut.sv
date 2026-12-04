// A type imported at FILE level (the $unit scope) is a type inside the
// module too: `$bits(tv_t)` must not turn `tv_t` into an implicit net
// (sv-tests RSD Cache/DCache.sv, `$bits(DCacheTagValidPath)`).
package P;
  typedef struct packed { logic valid; logic [3:0] tag; } tv_t;
endpackage
import P::*;
module top(input logic [4:0] a, output logic [4:0] b);
  logic [$bits(tv_t)-1:0] tmp [2];
  assign tmp[0] = a;
  assign b = tmp[0];
endmodule
