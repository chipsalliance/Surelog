// MixedLangCob vhdl_top_sv_record_conv: a SystemVerilog package's packed
// structs, the input and output port types of a SystemVerilog module.
package conv_pkg;
  typedef struct packed {
    logic [3:0] addr;
    logic [7:0] data;
    logic       we;
  } req_t;
  typedef struct packed {
    logic       ok;
    logic [7:0] val;
  } rsp_t;
endpackage

module sv_unit
  import conv_pkg::*;
  (input  req_t req,
   output rsp_t rsp);
  assign rsp.ok  = req.we;
  assign rsp.val = req.we ? req.data : {req.addr, ~req.addr};
endmodule
