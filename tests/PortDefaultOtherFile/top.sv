module top(input logic [7:0] a,
 output logic [7:0] y1, y2,
 output logic c1);
 sub u1(.a(a), .y(y1));
 sub u2(.a(a), .b(), .en(1'b0), .y(y2));
 assign c1 = 1'b0;
endmodule
