// A constant function staging values in a LOCAL unpacked array whose range
// has a NEGATIVE low bound.  The element store indexed by the raw (uint64_t)
// index, so `local_array[-1]` had no slot and `array_value(-1)` was left
// unfolded as `local_array[idx]` (ivtest br_gh674).  Expected: avm1 = -7,
// av0 = 0, avp1 = 7.
module top();
  function integer array_value(input integer idx);
    reg [31:0] local_array[1:-1];
    integer i;
    begin
      for (i = -1; i <= 1; i = i + 1) local_array[i] = i * 7;
      array_value = local_array[idx];
    end
  endfunction
  localparam avm1 = array_value(-1);
  localparam av0  = array_value(0);
  localparam avp1 = array_value(1);
endmodule
