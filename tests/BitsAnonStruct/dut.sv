// `$bits` of an ANONYMOUS struct / union type argument.  The type's
// keywords and members were compiled as expressions, one "Unsupported
// expression" each (ivtest bits3).  It folds: p_s = 48, p_u = 16,
// p_n = 40.
module top();
  localparam p_s = $bits(struct packed { int x; shortint y; });
  localparam p_u = $bits(union packed { shortint a; logic [15:0] b; });
  localparam p_n = $bits(struct packed { logic [7:0] t;
                                         struct packed { int i; } in; });
endmodule
