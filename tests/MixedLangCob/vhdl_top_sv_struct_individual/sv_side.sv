// MixedLangCob vhdl_top_sv_struct_individual: the SystemVerilog side, a
// package's packed struct used for an input and an output port.
package pair_pkg;
  typedef struct packed {
    logic [7:0] hi;
    logic [3:0] lo;
    logic       f;
  } pair_t;
endpackage

module sv_pair
  import pair_pkg::*;
  (input  pair_t i,
   output pair_t o);
  assign o.hi = {i.lo, i.lo} ^ i.hi;
  assign o.lo = i.hi[3:0];
  assign o.f  = ~i.f;
endmodule
