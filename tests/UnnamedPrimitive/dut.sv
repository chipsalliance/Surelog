// The instance name of a gate, a switch or a UDP is optional (IEEE 1800-2017
// 28.3, 29.8).  Every terminal, in order, with or without a name: an unnamed
// instance has no vpiName and the full name "$<primitive>$<line>_<column>".
primitive mux (o, a, b, s);
  output o; input a, b, s;
  table 0 ? 0 : 0; 1 ? 0 : 1; ? 0 1 : 0; ? 1 1 : 1; endtable
endprimitive

module top(input i1, i2, i3, i4, input [3:0] va, vb,
           output o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13,
           output [3:0] vo, inout w, x, y);
  and a1(o1, i1, i2), (o2, i3, i4);
  or (o3, i1, i2);
  and g[3:0] (vo, va, vb);
  pullup (w);
  bufif1 #2 (o4, i1, i2);
  nmos (o10, i1, i2);
  tranif1 (x, y, i3);
  not (o11, i4);
  buf (o12, o13, i1);
  tran (x, y);
  mux (o5, i1, i2, i3);
  mux m1(o6, i1, i2, i3), m2(o7, i3, i2, i1);
  mux (o8, i1, i2, i3), (o9, i3, i2, i1);
endmodule
