// semaphore::put is a FUNCTION (LRM 15.3.2), callable from a function
// (UVM 2020 uvm_sequence_base::clean_exit_sequence).
class seq;
  protected semaphore m_mutex;
  function new(); m_mutex = new(1); endfunction
  function void kill();
    m_mutex.put(1);
  endfunction
endclass
module top; endmodule
