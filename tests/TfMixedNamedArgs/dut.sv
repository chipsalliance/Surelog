// Positional arguments first, then named ones (LRM 13.5.4): the named
// argument binds the formal AFTER the positional ones, not an extra slot
// (UVM 2020 uvm_svcmd_dpi.svh: `uvm_re_comp(regex, .deglob(0))`).
import "DPI-C" function chandle re_comp(string re, bit deglob);
function chandle regcomp(string regex);
  return re_comp(regex, .deglob(0));
endfunction
module top; initial void'(regcomp("a")); endmodule
