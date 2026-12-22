// MixedLangCob sv_top_vhdl_gensub_generate: a SystemVerilog top
// instantiating, in an SV generate loop, a VHDL entity whose own for
// generate declares a generic function instance per iteration (VHDL-2019
// `parameter` keyword), with the SV loop index as the VHDL entity's
// generic.  Each check_<n> output is 1 for every input.
// Oracle: golden.vhd, top.sv written in VHDL, run under nvc (--std=2019)
// with every check TRUE.
// EXPECTED TO FAIL: check_1 and check_2 are not proven on read_uhdm's
// netlist: in each $paramod of lanes, every generate iteration calls
// iteration 0's generic function instance (uhdm2rtlil #2401).
module sv_top_vhdl_gensub_generate
  (input  logic [7:0] x,
   output logic check_1, check_2);
  logic [39:0] y [0:1];
  for (genvar k = 0; k < 2; k++) begin : g
    lanes #(.BASE(100 * k)) u (.x(x), .y(y[k]));
  end
  function automatic logic [9:0] exp(input int i, input int base);
    exp = 10'({2'b00, x} * (i + 1) + base + i);
  endfunction
  assign check_1 = y[0][9:0] == exp(0, 0) && y[0][19:10] == exp(1, 0)
                && y[0][29:20] == exp(2, 0) && y[0][39:30] == exp(3, 0);
  assign check_2 = y[1][9:0] == exp(0, 100) && y[1][39:30] == exp(3, 100);
endmodule
