// A bit or an element select of a parameter, read through its DECLARED
// range (chipsalliance/Surelog#4709): `u[4]` of `logic [4:7] u` is its most
// significant bit, `n[2]` of `int n [2:4] = '{10, 20, 30}` is 10.  Every
// c<n> folds to 1.
module top(output c1, c2, c3, c4, c5, c6, c7, c8);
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
endmodule
