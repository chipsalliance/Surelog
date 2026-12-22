// SV values bound to a VHDL TIME generic.  SV has no time type: a time
// literal is a number of the module's time unit (IEEE 1800 5.8), and so is a
// unitless number; either is that many units of TIME on the VHDL side.
`timescale 1ns/1ps
module sv_top_vhdl_time_generic (output logic check_1, check_2, check_3,
                                              check_4, check_5);
  logic [15:0] n1, w1, n2, w2, n3, w3, n4, w4, n5, w5;
  time_div #(.PERIOD(120ns)) u_lit (.n(n1), .w(w1));
  time_div #(.PERIOD(1.5us)) u_us  (.n(n2), .w(w2));
  time_div #(.PERIOD(120))   u_int (.n(n3), .w(w3));  // 120 x 1 ns
  time_div                   u_def (.n(n4), .w(w4));  // 40 ns
  sub_100ps                  u_sub (.n(n5), .w(w5));
  assign check_1 = n1 == 120 && w1 == 12;
  assign check_2 = n2 == 1500 && w2 == 150;
  assign check_3 = n3 == 120 && w3 == 12;
  assign check_4 = n4 == 40 && w4 == 4;
  assign check_5 = n5 == 50 && w5 == 5;
endmodule

`timescale 100ps/1ps
module sub_100ps (output logic [15:0] n, w);
  time_div #(.PERIOD(500)) u (.n(n), .w(w));  // 500 x 100 ps = 50 ns
endmodule
