// A generate-if comparing struct parameters / localparams (or an element of
// an array of them) folds on their packed values (chipsalliance/uhdm2rtlil
// #1924).  Expected: hit at k=2, hit2 at k=3, hit3 everywhere but k=1;
// u0 picks gen_creator/gen_owner/gen_iso at k=1/2/3, u1 none.
package p;
  parameter int BankW = 1;
  parameter int PageW = 3;
  typedef struct packed { logic [1:0] sel; logic [BankW+PageW-1:0] addr; } page_addr_t;
  parameter bit [BankW-1:0] SeedBank = 0;
  parameter bit [1:0] SeedInfoSel = 0;
  parameter page_addr_t SeedInfoPageSel [2] = '{
    '{ sel: SeedInfoSel, addr: {SeedBank, 3'd1} },
    '{ sel: SeedInfoSel, addr: {SeedBank, 3'd2} }
  };
  parameter page_addr_t IsolatedPageSel = '{ sel: SeedInfoSel, addr: {SeedBank, 3'd3} };
endpackage

module cfg import p::*; #(parameter logic [BankW-1:0] Bank = 0)
  (input logic [7:0] i, input logic c, o, s, output logic [7:0] q);
  for (genvar k = 0; k < 8; k++) begin : gen_priv
    localparam logic [PageW-1:0] CurPage = k;
    localparam page_addr_t CurAddr = '{sel: 2'd0, addr: {Bank, PageW'(CurPage)}};
    if (CurAddr == SeedInfoPageSel[0]) begin : gen_creator
      assign q[k] = i[k] & c;
    end else if (CurAddr == SeedInfoPageSel[1]) begin : gen_owner
      assign q[k] = i[k] & o;
    end else if (CurAddr == IsolatedPageSel) begin : gen_iso
      assign q[k] = i[k] & s;
    end else begin : gen_normal
      assign q[k] = i[k];
    end
  end
endmodule

module dut (input logic [7:0] i, input logic c, o, s,
            output logic [7:0] q0, q1, output logic [3:0] q, r, t);
  typedef struct packed { logic [1:0] sel; logic [3:0] addr; } pa_t;
  localparam pa_t P = '{sel: 2'd0, addr: 4'd2};
  localparam pa_t PA [2] = '{'{sel: 2'd0, addr: 4'd1}, '{sel: 2'd0, addr: 4'd3}};
  for (genvar k = 0; k < 4; k++) begin : g
    localparam pa_t C = '{sel: 2'd0, addr: k};
    if (C == P) begin : hit assign q[k] = 1; end else begin : miss assign q[k] = 0; end
    if (C == PA[1]) begin : hit2 assign r[k] = 1; end else begin : miss2 assign r[k] = 0; end
    if (C != PA[0]) begin : hit3 assign t[k] = 1; end else begin : miss3 assign t[k] = 0; end
  end
  cfg #(.Bank(0)) u0 (.i, .c, .o, .s, .q(q0));
  cfg #(.Bank(1)) u1 (.i, .c, .o, .s, .q(q1));
endmodule
