// A packed struct output of a SystemVerilog module, converted on the formal
// side by a VHDL instance: b_t(o) => r (#4760).
package spk;
  typedef struct packed { bit x; bit y; } a_t;
endpackage
module svsub import spk::*; (input bit i, output a_t o);
  assign o.x = i;
  assign o.y = ~i;
endmodule
