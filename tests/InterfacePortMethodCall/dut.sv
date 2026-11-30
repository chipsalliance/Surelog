// An interface function imported by a modport, called through an interface
// port (and an interface-array port element) is resolved (TNoC).
interface fif #(parameter int C = 2) ();
  logic [C-1:0] valid, ready;
  function automatic logic [C-1:0] get_ack();
    return valid & ready;
  endfunction
  modport sender (output valid, input ready, import get_ack);
  modport receiver (input valid, output ready, import get_ack);
endinterface

module fifo (fif.sender sender_if, output logic p);
  assign sender_if.valid = '1;
  always_comb p = |sender_if.get_ack();
endmodule

module sw (fif.receiver receiver_if[2], output logic [1:0] p);
  for (genvar i = 0; i < 2; i++) begin : g
    assign receiver_if[i].ready = '1;
    always_comb p[i] = |receiver_if[i].get_ack();
  end
endmodule

module top(output logic p, output logic [1:0] q);
  fif #(2) a();
  fif #(2) b[2]();
  fifo u(.sender_if(a), .p(p));
  sw v(.receiver_if(b), .p(q));
endmodule
