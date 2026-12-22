module top (input int x);
  for (genvar k = 0; k < 2; k++) begin : g
    lanes #(.BASE(100 * k)) u (.x(x));
  end
endmodule
