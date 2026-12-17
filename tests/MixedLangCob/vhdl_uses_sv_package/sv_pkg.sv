// MixedLangCob vhdl_uses_sv_package: a SystemVerilog package whose
// parameter, packed struct type and function a VHDL entity uses
// (`use work.sv_pkg.all;`), and a SystemVerilog top that instantiates
// that entity.
package sv_pkg;
  parameter int W = 6;
  typedef struct packed {
    logic [W-1:0] data;
    logic         par;
  } word_t;
  function automatic logic parity(input logic [W-1:0] d);
    return ^d;
  endfunction
endpackage
