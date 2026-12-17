module edge_top (input logic a, output logic y1, y2, y3, y4);
  bom_mixed u1 (.a(a), .y(y1));
  cr_only u2 (.a(a), .y(y2));
  latin1 u3 (.a(a), .y(y3));
  utf8_bom u4 (a, y4);
endmodule
