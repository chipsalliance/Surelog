// Specify-block forms the grammar rejected:
//  * `(a +=> y)` / `(a -=> y)`: the lexer's longest match makes `+=` / `-=`
//    one token, so the polarity parallel path never matched (ivtest
//    pr2972866, pr1587669);
//  * `edge[01, 0x, x1, 1x]`: `x1` lexes as one identifier, which no
//    edge_descriptor alternative accepted (ivtest pr1867332).
module top(input a, input clk, output y);
  assign y = a;
  specify
    specparam tps = 1;
    (a => y) = 1;
    (a +=> y) = 1;
    (a -=> y) = 1;
    (a *> y) = 1;
    (a +*> y) = 1;
    $setup(a, edge[01, 0x, x1, 1x] clk, tps);
  endspecify
endmodule
