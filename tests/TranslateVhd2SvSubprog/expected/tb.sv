// Translated from VHDL by Surelog -vhd2sv: tb.vhd

package tb_pkg;
  function automatic int twice(input int x);
    return (2 * x);
  endfunction
endpackage

module tb
  import tb_pkg::*;
 (
);
  timeunit 1fs;
  timeprecision 1fs;
  typedef struct packed {
    int a;
    logic b;
  } rec;
  logic clk = 1'b0;
  logic stop = 1'b0;
  int cnt = 0;
  logic p = 1'b0;
  logic [3:0] a4 = 4'b0011;
  logic [0:7] w8 = 8'b10110000;
  function automatic int add__1(input int a, input int b);
    return (a + b);
  endfunction
  function automatic int fact(input int n);
    if ((n <= 1))
      begin
        return 1;
      end
    return (n * fact((n - 1)));
  endfunction
  function automatic int sub(input int a, input int b = 1);
    return (a - b);
  endfunction
  function automatic int count();
    return cnt;
  endfunction
  function automatic void swap(inout int x, inout int y);
    int t = -2147483648;
    t = x;
    x = y;
    y = t;
  endfunction
  function automatic void mk(input int a, input logic b, output rec r);
    r.a = a;
    r.b = b;
    if ((a > 10))
      begin
        return;
      end
    r.a = (a * 2);
  endfunction
  always begin
    begin : vhd2sv_clkgen_1
      automatic longint vhd2sv_clkgen_1_period = 64'sd10000000;
      begin : vhd2sv_clkgen_1_body
        while ((!stop))
          begin
            clk <= 1'b1;
            #((vhd2sv_clkgen_1_period / 2));
            clk <= 1'b0;
            #((vhd2sv_clkgen_1_period / 2));
          end
        wait (1'b0);
      end
    end
    @(stop);
  end
  always begin
    do @(clk); while (!((clk === 1'b1)));
    cnt <= (cnt + 1);
  end
  int x = 3;
  int y = 3;
  rec r1 = '{a: -2147483648, b: 1'b0};
  rec r2 = '{a: -2147483648, b: 1'b0};
  logic [3:0] c4 = '0;
  logic [0:7] c8 = '0;
  always begin
    y = 8;
    swap(x, y);
    $display("add %0d %0d fact %0d swap %0d", add__1(x, y), add__2__1(a4, 2), fact(x), x);
    mk(4, 1'b1, r1);
    mk(20, 1'b0, r2);
    $display("mk %0d '%b' %0d sub 7 6 twice %0d", r1.a, r1.b, r2.a, tb_pkg::twice(x));
    c4 = rev__1(a4);
    c8 = rev__2(w8);
    $display("rev %b %b", c4, c8);
    begin : vhd2sv_waitn_2
      automatic int vhd2sv_waitn_2_n = 3;
      begin : vhd2sv_waitn_2_body
        for (int i = 1; (i <= vhd2sv_waitn_2_n); i = (i + 1))
          begin
            do @(clk); while (!((clk === 1'b1)));
          end
      end
    end
    $display("count %0d", count());
    begin : vhd2sv_pulse_3
      automatic longint vhd2sv_pulse_3_d = 64'sd4000000;
      begin : vhd2sv_pulse_3_body
        p <= 1'b1;
        #(vhd2sv_pulse_3_d);
        p <= 1'b0;
      end
    end
    $display("pulse '%b'", p);
    begin : vhd2sv_waitn_4
      automatic int vhd2sv_waitn_4_n = 2;
      begin : vhd2sv_waitn_4_body
        for (int i = 1; (i <= vhd2sv_waitn_4_n); i = (i + 1))
          begin
            do @(clk); while (!((clk === 1'b1)));
          end
      end
    end
    $display("count %0d", count());
    stop <= 1'b1;
    wait (1'b0);
  end
  function automatic int add__2__1(input logic [3:0] a, input int b);
    int r = b;
    for (int i = 3; ((i >= 0) && (i <= 3)); i = (i + (1'b0 ? 1 : -1)))
      begin
        if ((a[i] === 1'b1))
          begin
            r = (r + 1);
          end
      end
    return r;
  endfunction
  function automatic logic [3:0] rev__1(input logic [3:0] x);
    logic [3:0] r = '0;
    for (int i = 3; ((i >= 0) && (i <= 3)); i = (i + (1'b0 ? 1 : -1)))
      begin
        r[i] = x[((3 + 0) - i)];
      end
    return r;
  endfunction
  function automatic logic [0:7] rev__2(input logic [0:7] x);
    logic [0:7] r = '0;
    for (int i = 0; ((i >= 0) && (i <= 7)); i = (i + (1'b1 ? 1 : -1)))
      begin
        r[i] = x[((0 + 7) - i)];
      end
    return r;
  endfunction
endmodule
