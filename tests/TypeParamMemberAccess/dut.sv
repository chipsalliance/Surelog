// Member accesses through declarations typed by a `parameter type`, a
// packed array of an anonymous struct, and a parameter typed by a type
// parameter: none is an unresolved hierarchical reference (CVA6).
typedef struct packed { logic v; logic [3:0] c; } ex_s;
typedef struct packed { ex_s ex; logic [7:0] r; } sbe_s;

module tr #(parameter type entry_t = logic) (input logic clk, input entry_t e);
  entry_t q [$];
  entry_t item;
  function void show(entry_t s);
    $display("%h %h", s.ex, s.r);
  endfunction
  always @(posedge clk) begin
    q.push_back(e);
    item = q.pop_front();
    show(item);
  end
endmodule

module sb #(parameter type entry_t = logic) (input logic [1:0] i, output logic o);
  typedef struct packed { logic issued; entry_t sbe; } mem_t;
  mem_t [3:0] mem_n;
  mem_t st0;
  always_comb begin
    mem_n = '0; st0 = '0;
    mem_n[i].sbe.ex.v = 1'b1;
    st0.sbe.ex.c = 4'd2;
    o = mem_n[0].sbe.ex.v | st0.sbe.ex.v;
  end
endmodule

module iro #(parameter type fwd_t = logic) (input fwd_t f, output logic [3:0] o);
  always_comb for (int unsigned i = 0; i < 4; i++) o[i] = f.sbe[i].ex.v;
endmodule

module is #(parameter type entry_t = logic) (output logic [3:0] o);
  typedef struct packed { logic [3:0] st; entry_t [3:0] sbe; } fwd_t;
  fwd_t fwd;
  assign fwd = '0;
  iro #(.fwd_t(fwd_t)) u(.f(fwd), .o(o));
endmodule

module tlb #(parameter int unsigned N = 4, parameter type pte_t = logic)
  (output logic hit, output pte_t c);
  struct packed { logic [3:0] asid; logic valid; } [N-1:0] tags_q;
  struct packed { pte_t pte; } [N-1:0] content_q;
  assign tags_q = '0;
  assign content_q = '0;
  always_comb begin
    hit = 0; c = '0;
    for (int unsigned i = 0; i < N; i++)
      if (tags_q[i].valid && tags_q[i].asid == 0) begin
        hit = 1; c = content_q[i].pte;
      end
  end
endmodule

module dec #(parameter type it = logic, parameter it INT = '0) (output logic [3:0] o);
  always_comb o = INT.c;
endmodule

module top(input logic clk, input sbe_s e, input logic [1:0] i,
           output logic o, output logic [3:0] p, output logic hit,
           output sbe_s c, output logic [3:0] d);
  localparam ex_s X = '{v: 1'b1, c: 4'd5};
  tr #(.entry_t(sbe_s)) u_tr(.clk(clk), .e(e));
  sb #(.entry_t(sbe_s)) u_sb(.i(i), .o(o));
  is #(.entry_t(sbe_s)) u_is(.o(p));
  tlb #(.pte_t(sbe_s)) u_tlb(.hit(hit), .c(c));
  dec #(.it(ex_s), .INT(X)) u_dec(.o(d));
endmodule
