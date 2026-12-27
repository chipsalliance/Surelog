// Translated from VHDL by Surelog -vhd2sv: rtl/core.vhd

module sel
  import types_pkg::*;
 (
  input mode_t m,
  input logic [7:0] a,
  input logic [7:0] b,
  output logic [7:0] y
);
  always_comb begin
    case (m)
      M_PASS:
        begin
          y = a;
        end
      M_ADD:
        begin
          y = $unsigned(8'(($unsigned(a) + $unsigned(b))));
        end
      M_XOR:
        begin
          y = (a ^ b);
        end
      default:
        begin
          y = '0;
        end
    endcase
  end
endmodule

module core
  import types_pkg::*;
 #(
  parameter int W = 8
) (
  input logic clk,
  input logic rst,
  input logic en,
  input logic [1:0] op,
  input logic [(W - 1):0] a,
  input logic [(W - 1):0] b,
  output logic [(W - 1):0] q,
  output logic [3:0] cnt,
  output logic [3:0] flags
);
  mode_t m;
  logic [(W - 1):0] r;
  pair_t p;
  logic [3:0] inc;
  logic [3:0] n;
  always_comb begin
    case (op)
      2'b00:
        m = M_PASS;
      2'b01:
        m = M_ADD;
      2'b10:
        m = M_XOR;
      default:
        m = M_HOLD;
    endcase
  end
  sel u_sel (.m(m), .a(a), .b(b), .y(r));
  assign p.lo = r[3:0];
  assign p.hi = r[7:4];
  leaf #(.W(4), .K(3)) u_leaf (.a(p.lo), .y(inc));
  always_ff @(posedge clk or posedge rst) begin
    if (rst === 1'b1)
      begin
        q <= '0;
        n <= 4'(0);
      end
    else
      begin
        if ((en === 1'b1))
          begin
            q <= r;
            if ((int'(n) == 15))
              begin
                n <= 4'(0);
              end
            else
              begin
                n <= 4'((int'(n) + 1));
              end
          end
      end
  end
  assign cnt = n;
  assign flags = ((inc === 4'b0000) ? {1'b1, 1'b0, 1'b0, p.hi[0]} : (inc ^ p.hi));
endmodule
