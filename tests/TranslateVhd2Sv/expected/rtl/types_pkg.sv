// Translated from VHDL by Surelog -vhd2sv: rtl/types_pkg.vhd

package types_pkg;
  localparam int LANES = 2;
  typedef enum logic [1:0] {M_PASS, M_ADD, M_XOR, M_HOLD} mode_t;
  typedef struct packed {
    logic [3:0] lo;
    logic [3:0] hi;
  } pair_t;
endpackage
