// A constant function call that omits trailing arguments uses their default
// values (IEEE 1800-2023 13.5.3).  A default is evaluated in the scope that
// contains the function, so Y is a + x with the MODULE x (10): 11, not 21.
module top(output int g1, g2, y);
  localparam int a = 1;
  localparam int x = 10;
  function automatic int g(int p, int q = 3);
    return p + q;
  endfunction
  function automatic int f(int x = 20, int y = a + x);
    return y;
  endfunction
  localparam int G1 = g(1);      // 4
  localparam int G2 = g(1, 5);   // 6
  localparam int Y = f();        // 11
  assign g1 = G1;
  assign g2 = G2;
  assign y = Y;
endmodule
