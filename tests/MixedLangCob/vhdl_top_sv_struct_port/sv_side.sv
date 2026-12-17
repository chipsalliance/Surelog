// MixedLangCob vhdl_top_sv_struct_port: a SystemVerilog package's packed
// struct used as the port type of a SystemVerilog module, and by a VHDL
// top (`use work.bus_pkg.all;`) for the signals it connects to it.
package bus_pkg;
  typedef struct packed {
    logic [3:0] addr;
    logic [7:0] data;
    logic       we;
  } req_t;
endpackage

module sv_mem_if
  import bus_pkg::*;
  (input  req_t       req,
   output logic [7:0] rdata,
   output logic [3:0] last_addr);
  assign rdata     = req.we ? 8'h00 : {req.addr, req.addr};
  assign last_addr = req.addr ^ {4{req.we}};
endmodule
