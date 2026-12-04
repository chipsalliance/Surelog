// foreach over a member path of a class handle declared in a nested block
// (UVM 2020 uvm_resource_pool::find_unused_resources).
class D; int access[string]; endclass
virtual class B; D dbg; endclass
class Pool;
  B rtab[string];
  function int f();
    int reads = 0;
    foreach (rtab[name]) begin
      for (int i = 0; i < 2; i++) begin
        B r;
        r = rtab[name];
        foreach (r.dbg.access[str]) reads += r.dbg.access[str];
      end
    end
    return reads;
  endfunction
  function int g(B r);
    int reads = 0;
    foreach (r.dbg.access[str]) reads++;
    return reads;
  endfunction
endclass
module top; Pool p; endmodule
