// A typedef taken from ANOTHER class (`types::shared_q_t`, itself a
// specialization): a member of a variable of that type resolves
// (UVM 2020 uvm_resource_pool::table_q_t, `rq.value`).
class shared#(type T=int); T value; endclass
class types;
  typedef int sv_q_t[$];
  typedef shared#(sv_q_t) shared_q_t;
endclass
class pool;
  typedef types::shared_q_t table_q_t;
  table_q_t rq;
  function void add(int x);
    rq = new();
    rq.value.push_back(x);
  endfunction
endclass
module top; initial begin pool p = new; p.add(1); end endmodule
