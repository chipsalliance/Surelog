// A NET cannot have a dynamic (unsized) dimension -- dynamic arrays are
// variables (LRM 6.7.1, 7.5).  `wire x[];` was accepted (ivtest
// net_darray_fail); it now reports PA0215.  Legal, and reporting nothing:
// a fixed-size net array, a dynamic VARIABLE array, and a dynamic array of a
// typedef'd type, which the grammar parses as a user-defined-nettype net
// declaration (riscv-dv's `riscv_reg_t all_gpr[] = {...}`).
module top;
  typedef enum {A, B} e_t;
  wire x[];
  wire w[3:0];
  logic d[];
  e_t arr[] = {A, B};
endmodule
