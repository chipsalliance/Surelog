module t(input logic clk, input logic [3:0] a, output logic [3:0] q);
  initial $display("start");
  always_ff @(posedge clk) begin
    q <= a;
    $display("q=%d", q);
    if (a == 4'hf) $error("bad");
  end
  always_comb assert (a != 4'h7) else $error("seven");
  assert property (@(posedge clk) a == 4'h1 |=> $past(a) == 4'h1);
  cover property (@(posedge clk) $rose(a[0]));
endmodule
