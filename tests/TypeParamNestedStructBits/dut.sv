// `$bits` of a struct type parameter whose type-parameter member sits one
// struct DEEPER: entry_t = { req_x_t { req_t req; 3 flags }, way_t }.
// Expected W = 48 + 3 + 4 = 55 (was 8: only the direct member way_t was
// substituted).  CVA6 hpdcache_rtab's `$bits(rtab_entry_t)` was 7, not 155.
module rtab #(parameter type entry_t = logic) (output int unsigned w);
  localparam int unsigned W = $bits(entry_t);
  assign w = W;
endmodule
module ctrl #(parameter type req_t = logic, parameter type way_t = logic) (output int unsigned w);
  typedef struct packed { req_t req; logic from_rtab, is_error, err_scrubbing; } req_x_t;
  typedef struct packed { req_x_t req; way_t way_fetch; } entry_t;
  rtab #(.entry_t(entry_t)) r (.w(w));
endmodule
module dut (output int unsigned w);
  typedef struct packed { logic [39:0] addr; logic [7:0] op; } req_t;
  typedef logic [3:0] way_t;
  ctrl #(.req_t(req_t), .way_t(way_t)) c (.w(w));
endmodule
