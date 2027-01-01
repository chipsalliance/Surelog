// Translated from VHDL by Surelog -vhd2sv: tb.vhd

module counter (
  input logic clk,
  input logic rst,
  input logic en,
  output logic [3:0] q
);
  timeunit 1fs;
  timeprecision 1fs;
  logic [3:0] r = '0;
  always_ff @(posedge clk or posedge rst) begin
    if (rst === 1'b1)
      begin
        r <= '0;
      end
    else
      begin
        if ((en === 1'b1))
          begin
            r <= 4'((r + 1));
          end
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
  logic rst;
  logic en = 1'b0;
  logic [3:0] q;
  counter dut (.clk(clk), .rst(rst), .en(en), .q(q));
  always begin
    clk <= #(5ns) (~clk);
    @(clk);
  end
  initial begin
    rst <= 1'b1;
    rst <= #(12ns) 1'b0;
  end
  initial begin
    en <= #(20ns) 1'b1;
    en <= #(61ns) 1'b0;
    en <= #(80ns) 1'b1;
  end
  always begin
    begin : vhd2sv_wait_1
      logic last;
      do begin
        last = clk;
        @(clk);
      end while (!(last === 1'b0 && clk === 1'b1));
    end
    $display("q = %0d", int'(q));
    if (($signed({1'b0, q}) == 6))
      begin
        $finish;
      end
  end
endmodule
