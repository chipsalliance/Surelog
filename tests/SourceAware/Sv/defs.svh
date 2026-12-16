// defs.svh: included twice, under different definitions
`ifndef DEFS_ONCE
`define WIDTH_OF(n) (n)  /* macro with an argument */
`define EMPTY
`define CAT(a,b) a``b
`define STR(x) `"x`"
`define NESTED(n) `WIDTH_OF(n)
`endif
