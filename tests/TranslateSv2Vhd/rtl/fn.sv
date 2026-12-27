// TranslateSv2Vhd: a function, not translated yet: refused, and the file
// is not written.
module fn (input logic [3:0] a, output logic [3:0] y);
  function automatic logic [3:0] inc(input logic [3:0] x);
    return x + 1'b1;
  endfunction
  assign y = inc(a);
endmodule
