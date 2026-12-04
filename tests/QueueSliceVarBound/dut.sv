// A queue slice may have variable bounds (LRM 7.10.1), also in a module
// definition and in an out-of-class method body (UVM 1.2
// uvm_sequencer_base::grant_queued_locks: `arb_sequence_q[0:b-1]`).
class R; int request; endclass
class C;
  R arb_q[$];
  extern function void grant();
endclass
function void C::grant();
  R l[$];
  int b = arb_q.size();
  if (b != 0) l = arb_q[0:b-1];
endfunction
module top;
  int q[$], r[$];
  int n;
  initial begin C c = new; c.grant(); n = 2; r = q[0:n-1]; end
endmodule
