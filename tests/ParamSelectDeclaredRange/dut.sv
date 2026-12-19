// A bit or an element select of a parameter, read through its DECLARED
// range (chipsalliance/Surelog#4709): `u[4]` of `logic [4:7] u` is its most
// significant bit, `n[2]` of `int n [2:4] = '{10, 20, 30}` is 10.  A row of
// a packed parameter of several dimensions, with negative or ascending
// bounds, is the row of that index in the declared range (#4725).  Every
// c<n> is 1 (Verilator 5.032) and folds to 1.  A row of a typedef'd row
// type, `row_t [0:1]` of `typedef ut_e [0:2] row_t`, is 6 bits, and its
// element 2 (c25..c28, uhdm2rtlil's stamped_gen_param).
package psdr;
  typedef logic [1:0] ut_e;
  typedef ut_e [0:2] row_t;
  typedef struct packed {
    logic [3:0] pad;
    row_t [0:1] U;
    logic [1:0] cfg;
  } impl_t;
  localparam impl_t IMPL = '{pad: 4'h9, U: 12'b01_01_10_10_10_11, cfg: 2'b11};
endpackage

module top(output c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
           c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26,
           c27, c28);
  localparam logic [4:7] u = 4'b1000;
  localparam logic [7:4] ud = 4'b1000;
  localparam int n [2:4] = '{10, 20, 30};
  localparam int nd [7:6] = '{40, 50};
  assign c1 = u[4] == 1'b1;
  assign c2 = u[7] == 1'b0;
  assign c3 = ud[7] == 1'b1;
  assign c4 = ud[4] == 1'b0;
  assign c5 = n[2] == 10;
  assign c6 = n[4] == 30;
  assign c7 = nd[7] == 40;
  assign c8 = nd[6] == 50;
  // P[1] = 4'hc, P[0] = 4'h3, P[-1] = 4'ha.
  localparam bit signed [1:-1][0:3] P = 12'hc3a;
  // Ascending rows: Q[-1] = 4'h5, Q[0] = 4'ha, Q[1] = 4'h7.
  localparam logic [-1:1][3:0] Q = 12'h5a7;
  // R[0] = 4'h3, R[1] = 4'hc, rows indexed -2 (msb) to 1.
  localparam logic [0:1][-2:1] R = 8'h3c;
  // Three dimensions: T[1] = 4'b1001, T[1][0] = 2'b10, T[1][-1] = 2'b01.
  localparam logic [1:0][0:-1][0:1] T = 8'b1001_1100;
  localparam bit [0:3] ROW = P[1];
  localparam bit [3:0] ROWD = P[1];
  localparam bit [3:0] PM1 = P[-1];
  localparam logic [3:0] QM1 = Q[-1];
  localparam logic [3:0] Q1 = Q[1];
  localparam logic [-2:1] R1 = R[1];
  localparam logic [3:0] T1 = T[1];
  assign c9 = ROW[0] == 1'b1;
  assign c10 = ROW[3] == 1'b0;
  assign c11 = ROWD[3] == 1'b1;
  assign c12 = PM1 == 4'ha;
  assign c13 = QM1 == 4'h5;
  assign c14 = Q1 == 4'h7;
  assign c15 = R1 == 4'hc;
  assign c16 = R1[-2] == 1'b1;
  assign c17 = R1[1] == 1'b0;
  assign c18 = P[0] == 4'h3;
  assign c19 = Q[0][3] == 1'b1;
  assign c20 = P[1][0] == 1'b1;
  assign c21 = P[1][3] == 1'b0;
  assign c22 = T1 == 4'b1001;
  assign c23 = T[1][0] == 2'b10;
  assign c24 = T[1][-1] == 2'b01;
  localparam psdr::row_t U0 = psdr::IMPL.U[0];
  localparam psdr::row_t U1 = psdr::IMPL.U[1];
  assign c25 = U0 == 6'b01_01_10;
  assign c26 = U1 == 6'b10_10_11;
  assign c27 = U0[2] == 2'b10;
  assign c28 = U1[0] == 2'b10;
endmodule
