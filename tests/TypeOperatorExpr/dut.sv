// IEEE 1800-2017 6.23: `type(...)` as an expression operand -- compared, or
// as a case expression and case item -- and a bare `$root` as a scope
// argument (sv-tests type_op_compare, coverage_routines).
module top #(parameter type T = type(logic [11:0])) ();
  int unsigned i;
  initial begin
    case (type(T))
      type(logic [11:0]): ;
      default: $stop;
    endcase
    if (type(T) != type(logic [11:0])) $stop;
    i = $coverage_control(1, 2, 3, $root);
  end
endmodule
