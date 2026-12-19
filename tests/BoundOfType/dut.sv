// `$high` / `$low` / `$left` / `$right` of a data type whose range uses a
// parameter (`$high(logic [N-1:0])`, chipsalliance/Surelog#4728): the type is
// one typespec operand, not an "Unsupported expression"; every instance
// folds the bounds of its own parameter value.
module m #(parameter int N = 5) (output int h, output int l, output int lt,
                                 output int rt, output int s);
  localparam int H = $high(logic [N-1:0]);
  localparam int L = $low(logic [N-1:0]);
  assign h = H;
  assign l = L;
  assign lt = $left(bit [0:N]);
  assign rt = $right(bit [0:N]);
  assign s = $size(logic [N-1:0]);
endmodule

module top(output wire check_1, output wire check_2, output wire check_3,
           output wire check_4, output wire check_5, output wire check_6,
           output wire check_7, output wire check_8, output wire check_9,
           output wire check_10);
  int h1, l1, lt1, rt1, s1, h2, l2, lt2, rt2, s2;
  m u1 (.h(h1), .l(l1), .lt(lt1), .rt(rt1), .s(s1));
  m #(.N(9)) u2 (.h(h2), .l(l2), .lt(lt2), .rt(rt2), .s(s2));
  // The issue's case, in this module.
  localparam int N = 5;
  localparam int H = $high(logic [N-1:0]);
  localparam int L = $low(logic [N-1:0]);
  localparam int S = $size(logic [N-1:0]);
  assign check_1 = (h1 == 4) && (l1 == 0);
  assign check_2 = (lt1 == 0) && (rt1 == 5);
  assign check_3 = (s1 == 5);
  assign check_4 = (h2 == 8) && (l2 == 0);
  assign check_5 = (lt2 == 0) && (rt2 == 9);
  assign check_6 = (s2 == 9);
  assign check_7 = (H == 4) && (L == 0) && (S == 5);
  // An ascending range and a negative bound.
  assign check_8 = ($high(bit [2:7]) == 7) && ($low(bit [2:7]) == 2);
  assign check_9 = ($high(logic [3:-2]) == 3) && ($low(logic [3:-2]) == -2);
  assign check_10 = ($left(logic [3:-2]) == 3) && ($right(logic [3:-2]) == -2);
endmodule
