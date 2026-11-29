// `disable`, `forever` and `$display` inside constant functions.
//  * `disable body` from inside a loop: the disable's target was not found
//    (its enclosing loop / if had no VpiParent yet while the loop body
//    compiled), and the evaluator had no case for `disable` at all
//    (ivtest constfunc9).
//  * `forever` was an unsupported statement (ivtest constfunc10).
//  * `$display` in a constant function is ignored (LRM 13.4.3), not an
//    unsupported statement (ivtest constfunc13).
// Expected: p_while = p_forever = 256, p_disp = 6, p_ret = 7.
module top();
  function [31:0] pow2_while(input [5:0] x);
    begin : body
      pow2_while = 1;
      while (1) begin : loop
        if (x == 0) disable body;
        pow2_while = 2 * pow2_while;
        x = x - 1;
        disable loop;
        pow2_while = 0;
      end
    end
  endfunction

  function [31:0] pow2_forever(input [5:0] x);
    begin : body
      pow2_forever = 1;
      forever begin : loop
        if (x == 0) disable body;
        pow2_forever = 2 * pow2_forever;
        x = x - 1;
      end
    end
  endfunction

  function [7:0] with_display(input [7:0] a);
    begin
      with_display = a + 1;
      $display("with_display = %d", with_display);
    end
  endfunction

  function [7:0] disable_self(input [7:0] a);
    begin
      disable_self = a;
      if (a > 3) disable disable_self;
      disable_self = 0;
    end
  endfunction

  localparam p_while   = pow2_while(8);
  localparam p_forever = pow2_forever(8);
  localparam p_disp    = with_display(5);
  localparam p_ret     = disable_self(7);
endmodule
