// Surelog #4919: a size cast keeps the signedness of its operand
// (IEEE 1800-2017 6.24.1), and $signed reads its operand's bits as two's
// complement (20.5).  Expected values: Verilator 5.032 and Yosys read_verilog.
module top(output logic signed [31:0] o1, o2, o3, o4, o5, o6, o7, o8, o9,
           o10, o11, o12, o13, o14, o15, o16, o17, o18,
           output logic [31:0] u1, u2, u3, u4, u5, u6, u7,
           output logic [7:0] b1);
  localparam logic signed [7:0] S8 = -5;
  parameter signed [7:0] PS8 = 8'sd251;
  localparam logic [7:0] LU = 8'hFB;
  parameter PI = -5;
  localparam logic [7:0] N4 = 4'(-5);
  localparam int P1 = 32'($signed(8'(-5)));
  localparam int P2 = 16'(S8);
  localparam int P3 = 4'(-5);
  localparam int P4 = 32'($signed(8'd251));
  // The table of #4919
  assign o1 = 8'(-5);                    // -5: 8'(-5) is signed
  assign o2 = $signed(8'(-5));           // -5
  assign o3 = 32'($signed(8'(-5)));      // -5 (was -123)
  assign o4 = 32'($signed(8'd251));      // -5 (was 251)
  assign o5 = 32'(8'(-5));               // -5
  // Related forms
  assign o6 = 16'(S8);                   // -5
  assign o7 = 16'(PS8);                  // -5
  assign o8 = 4'(-5);                    // -5
  assign o9 = 32'(4'(-5));               // -5
  assign o10 = 32'({4'hF, 4'hB});        // 251: a concatenation is unsigned
  assign o11 = 32'($signed({4'hF, 4'hB})); // -5
  assign o12 = P1;                       // -5
  assign o13 = P2;                       // -5
  assign o14 = P3;                       // -5
  assign o15 = P4;                       // -5
  assign o16 = 32'(-8'sd5);              // -5
  assign o17 = 16'(1 ? -8'sd5 : -8'sd3); // -5
  assign o18 = 16'(-8'sd5 >>> 1);        // -3
  assign u1 = 32'($unsigned(8'(-5)));    // 251
  assign u2 = $unsigned(-5);             // 4294967291
  assign u3 = 32'(8'sd5 + 8'd3);         // 8
  assign u4 = 32'(S8 + 8'd0);            // 251: mixed operands are unsigned
  assign u5 = $signed(8'd5);             // 5
  assign u6 = 16'(LU);                   // 251
  assign u7 = 16'(PI);                   // 4294967291: PI is a signed integer
  assign b1 = N4;                        // 8'hFB
endmodule
