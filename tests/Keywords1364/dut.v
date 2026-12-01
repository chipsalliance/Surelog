`begin_keywords "1364-2001-noconfig"
/* c */ `celldefine /* c */ // c
// IEEE 1800-2017 22.14: in a 1364 keyword region the SystemVerilog-only
// keywords (`int`, `string`, `rand`, ...) are identifiers, and with
// "-noconfig" so are the library-map ones (`instance`).  A comment may
// follow a line directive; an attributed null statement and an empty
// labelled fork are statements; a UDP takes `#(...)` as a delay.
module top;
  reg int;
  reg [8*4:1] string;
  wire rand = int;
  sub instance (int);
  initial begin
    (* attr = 0 *) ;
    ;
  end
  initial fork : fl join : fl
  real d;
  wire o;
  inv_u #(d, 0) u (o, int);
endmodule
`endcelldefine
module sub(input i); endmodule
primitive inv_u (out, in);
  output out; input in;
  table 0 : 1; 1 : 0; endtable
endprimitive
`end_keywords
