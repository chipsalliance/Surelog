// Translated from VHDL by Surelog -vhd2sv: tb.vhd

module counter (
  input logic clk,
  input logic rst,
  output logic [3:0] q
);
  timeunit 1fs;
  timeprecision 1fs;
  logic [3:0] r;
  always_ff @(posedge clk or posedge rst) begin
    if (rst === 1'b1)
      begin
        r <= '0;
      end
    else
      begin
        r <= 4'((r + 1));
      end
  end
  always begin
    q <= r;
    @(r);
  end
endmodule

module tb (
);
  timeunit 1fs;
  timeprecision 1fs;
  logic clk = 1'b0;
  logic rst = 1'b1;
  logic [3:0] q;
  int seen = 0;
  counter dut (.clk(clk), .rst(rst), .q(q));
  always begin
    clk <= 1'b1;
    #(5ns);
    clk <= 1'b0;
    #(5ns);
  end
  always begin
    #(12ns);
    rst <= 1'b0;
    wait (1'b0);
  end
  int k = 0;
  always begin
    do @(rst); while (!((rst === 1'b0)));
    $display("out of reset");
    while ((k < 5))
      begin
        begin : vhd2sv_wait_1
          logic last;
          do begin
            last = clk;
            @(clk);
          end while (!(last === 1'b0 && clk === 1'b1));
        end
        k = (k + 1);
      end
    seen <= int'(q);
    $display("seen before the wait = %0d", seen);
    #(1ns);
    $display("seen = %0d", seen);
    if (!((seen == 5)))
      $error("the counter is not at 5");
    if (!(($signed({1'b0, q}) == 4)))
      $warning("q is not 4");
    $finish;
  end
endmodule
