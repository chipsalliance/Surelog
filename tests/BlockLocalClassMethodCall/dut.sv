// A class variable declared in a nested begin/end block of a method:
// a method call through it is checked against its CLASS
// (UVM 2020 uvm_report_handler::dump_state).
class server; function void report_summarize(); endfunction endclass
class handler;
  function void dump_state();
    string s;
    begin
      server srvr;
      srvr.report_summarize();
    end
  endfunction
endclass
module top; endmodule
