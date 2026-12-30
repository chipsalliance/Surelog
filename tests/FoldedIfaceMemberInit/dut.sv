// An interface definition (uhdmallInterfaces) holds its members' initial
// values as a module definition does: a variable's initializer as the Expr
// of its net, a net declaration assignment as a continuous assignment
// (#4990).  -checkfolded compares interface definitions with their
// instances too ("interface ..." kinds).
interface ii_if;
  logic [9:0] start_addr = '1;
  wire [3:0] w = 4'h5;
endinterface
interface sim_sram_if;
  parameter int W = 10;
  logic [W-1:0] start_addr = '1;
endinterface
module ii (output logic [9:0] o, output logic [9:0] o2, output logic [3:0] o3);
  ii_if u ();
  sim_sram_if s ();
  assign o = u.start_addr;
  assign o2 = s.start_addr;
  assign o3 = u.w;
endmodule
