// Two instances of one module, connected to interfaces of different
// parameters.  A generate condition on a parameter of the interface port is
// evaluated in the interface INSTANCE each instance is connected to: u_a
// (DLY=1) elaborates g_reg, u_b (DLY=0) elaborates g_comb.  Evaluated in the
// interface definition, both got the branch of the default value.
interface bus_if #(parameter int DLY = 1) (input logic clk);
    logic       vld;
    logic [7:0] dat;
    modport sub (input clk, vld, dat);
endinterface

module consumer (bus_if.sub sub, output logic [7:0] q);
    generate
    if (sub.DLY == 0) begin : g_comb
        assign q = sub.dat;
    end else begin : g_reg
        always_ff @(posedge sub.clk) if (sub.vld) q <= sub.dat;
    end
    endgenerate
endmodule

module top (input logic clk, input logic [7:0] a, b, input logic va, vb, output logic [7:0] qa, qb);
    bus_if #(.DLY(1)) bus_a (.clk(clk));
    bus_if #(.DLY(0)) bus_b (.clk(clk));
    assign bus_a.vld = va; assign bus_a.dat = a;
    assign bus_b.vld = vb; assign bus_b.dat = b;
    consumer u_a (.sub(bus_a), .q(qa));   // registered
    consumer u_b (.sub(bus_b), .q(qb));   // combinational
endmodule
