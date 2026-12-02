// ANSI ports without a direction keyword (LRM 23.2.2.3 examples): the first
// defaults to inout, later ones inherit the previous direction, and each
// keeps its OWN data type -- an implicit range, a net type, or an integer
// atom type.  These reached the interface-port branch and raised
// "Undefined type" (hdlconvertor std2017 p705).
module mh16([5:0] x, wire y);              // inout logic [5:0] x; inout wire y
endmodule
module mh17(input var integer x, wire y);  // input var integer x; input wire y
endmodule
module mh19(output signed [5:0] x, integer y); // output ... ; output var integer y
endmodule
