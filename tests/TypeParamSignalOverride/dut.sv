// A signal declared with a `parameter type` takes the type the INSTANCE
// binds, not the definition's default -- in a module and in an interface
// (cv32e40x obi_if `REQ_TYPE req_payload` bound to obi_data_req_t).
package p;
  typedef struct packed { logic [31:0] addr; } inst_req_t;
  typedef struct packed { logic [31:0] addr; logic we; logic [3:0] be; } data_req_t;
endpackage
module m import p::*; #(parameter type REQ_TYPE = inst_req_t) (output logic o);
  REQ_TYPE req_payload;
  assign o = ^req_payload;
endmodule
interface obi_if import p::*; #(parameter type REQ_TYPE = inst_req_t);
  REQ_TYPE req_payload;
endinterface
module dut import p::*; (output logic o, output logic we_o);
  m #(.REQ_TYPE(data_req_t)) u(.o);
  obi_if #(.REQ_TYPE(data_req_t)) dif();
  assign we_o = dif.req_payload.we;
endmodule
