// Translated from VHDL by Surelog -vhd2sv: tb.vhd

module tb (
);
  timeunit 1fs;
  timeprecision 1fs;
  function automatic int vhd2sv_in_range(input int v, input int lo, input int hi);
    if (v < lo || v > hi) $fatal(1, "value %0d outside of range %0d to %0d", v, lo, hi);
    return v;
  endfunction
  typedef enum logic [1:0] {\'0' , \'1' , \'2' , X} digit;
  typedef enum logic [1:0] {idle, run, done} state;
  typedef int up;
  typedef int dn;
  byte unsigned cs = 8'd113;
  byte unsigned c;
  string s = "hello";
  digit d = \'1' ;
  state st = idle;
  real r = -1.7976931348623157e+308;
  always begin
    c = 8'd65;
    $display("char %c '%c' %0d", c, c, int'(c));
    c = s[(2) - 1];
    s[(1) - 1] = 8'(vhd2sv_in_range((int'(c) - 32), 0, 255));
    $display("string %s %s%s", s, ((c == 8'd101) ? string'("true") : string'("false")), ((c < 8'd102) ? string'("true") : string'("false")));
    c = 8'(vhd2sv_in_range(int'(c) + 1, 0, 255));
    $display("succ %c%c", c, 8'(vhd2sv_in_range(int'(c) - 1, 0, 255)));
    $display("digit %s %s %s %s%0d", ((d == \'0' ) ? string'("'0'") : (d == \'1' ) ? string'("'1'") : (d == \'2' ) ? string'("'2'") : string'("x")), ((digit'(vhd2sv_in_range(int'(d) + 1, 0, 3)) == \'0' ) ? string'("'0'") : (digit'(vhd2sv_in_range(int'(d) + 1, 0, 3)) == \'1' ) ? string'("'1'") : (digit'(vhd2sv_in_range(int'(d) + 1, 0, 3)) == \'2' ) ? string'("'2'") : string'("x")), ((X == \'0' ) ? string'("'0'") : (X == \'1' ) ? string'("'1'") : (X == \'2' ) ? string'("'2'") : string'("x")), ((int'(d) < int'(\'2' )) ? string'("true") : string'("false")), 3);
    st = state'(vhd2sv_in_range(2, 0, 2));
    $display("state %s %s %s %s", ((st == idle) ? string'("idle") : (st == run) ? string'("run") : string'("done")), ((state'(vhd2sv_in_range(int'(st) - 1, 0, 2)) == idle) ? string'("idle") : (state'(vhd2sv_in_range(int'(st) - 1, 0, 2)) == run) ? string'("run") : string'("done")), ((state'(vhd2sv_in_range(int'(run) - 1, 0, 2)) == idle) ? string'("idle") : (state'(vhd2sv_in_range(int'(run) - 1, 0, 2)) == run) ? string'("run") : string'("done")), ((state'(vhd2sv_in_range(int'(run) + 1, 0, 2)) == idle) ? string'("idle") : (state'(vhd2sv_in_range(int'(run) + 1, 0, 2)) == run) ? string'("run") : string'("done")));
    $display("int %0d %0d %0d %0d 6", vhd2sv_in_range((5) - 1, 0, 15), vhd2sv_in_range((5) + 1, 0, 15), vhd2sv_in_range((5) + 1, 0, 15), vhd2sv_in_range((5) - 1, 0, 15));
    r = (real'(int'(c)) * 0.5);
    $display("real %.15g %.15g", r, (2.0 * real'((3))));
    cs <= c;
    #(1ns);
    $display("signal %c", cs);
    wait (1'b0);
  end
endmodule
