// Two parse fixes:
//  * an escaped identifier ends at ANY white space, a newline included
//    (LRM 5.6.1): `\c_d` right before the newline did not lex (ivtest
//    escape2a).  The error-free read keeps line numbers: nothing shifts.
//  * an edge identifier on a simple module path, `(posedge clk => q) = 1;`
//    (ivtest br_gh1497a/b; Icarus and commercial tools accept it).
module m (\a_b ,
\c_d
) ;
input \a_b ;
output \c_d ;
assign \c_d = \a_b ;
endmodule

module ff(input clk, input d, output reg q, output reg [1:0] qq);
  always @(posedge clk) begin q <= d; qq <= {d, d}; end
  specify
    (posedge clk => q) = 0.25;
    (negedge clk => q) = 0.25;
    (posedge clk *> qq) = 0.5;
  endspecify
endmodule
