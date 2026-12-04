// `typedef CLS::T alias;` inside a class, CLS::T a typedef of a class
// (UVM 2020 uvm_resource_pool: `typedef uvm_resource_types::rsrc_shared_q_t
// table_q_t;`).
package p;
  class uvm_resource_base; endclass
  class uvm_shared #(type T = int);
    T value;
  endclass
  class uvm_resource_types;
    typedef uvm_resource_base rsrc_sv_q_t[$];
    typedef uvm_shared#(rsrc_sv_q_t) rsrc_shared_q_t;
  endclass
  class uvm_resource_pool;
    typedef uvm_resource_types::rsrc_shared_q_t table_q_t;
    table_q_t rtab [string];
    function int n(string s);
      table_q_t rq;
      rq = rtab[s];
      return rq.value.size();
    endfunction
  endclass
endpackage
module top; import p::*; uvm_resource_pool rp; endmodule
