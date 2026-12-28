// TranslateSv2Vhd: a function that reads a signal of its module (a VHDL
// pure function reads none): refused, and the file is not written.
module fn (input logic [3:0] a, output logic [3:0] y);
  function automatic logic [3:0] inc();
    return a + 1'b1;
  endfunction
  assign y = inc();
endmodule
