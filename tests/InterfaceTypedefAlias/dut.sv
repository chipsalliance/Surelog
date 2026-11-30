// A typedef imported through an interface port (`typedef types.hdr_t hdr_t;`)
// whose interface declaration is itself an ALIAS resolves to the struct
// (TNoC tnoc_packet_deserializer).
interface typ #(parameter int W = 4) ();
  typedef enum logic [1:0] {A, B, C} pt_e;
  typedef struct packed { pt_e packet_type; logic [W-1:0] dest; } hdr_fields;
  typedef hdr_fields hdr_t;
endinterface
module des #(parameter int H = 2) (typ types, input logic [5:0] d, output logic o);
  typedef types.hdr_t hdr_t;
  if (H > 1) begin : g_multi
    function automatic logic f();
      hdr_t h;
      h = hdr_t'(d);
      return (h.packet_type == 2'd1);
    endfunction
    always_comb o = f();
  end else begin : g_single
    assign o = 1'b0;
  end
endmodule
module mid (typ types, input logic [5:0] d, output logic o);
  des #(2) u(.types(types), .d(d), .o(o));
endmodule
module top(input logic [5:0] d, output logic [1:0] o);
  typ #(4) types();
  typ #(6) types2();
  mid m0(.types(types), .d(d), .o(o[0]));
  mid m1(.types(types2), .d(d), .o(o[1]));
endmodule
