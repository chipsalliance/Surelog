-- The operators libraries ieee and std declare on a record type are calls
-- of the library's functions (chipsalliance/Surelog#4716): VHDL predefines
-- no arithmetic on a record, so `a + b` of two complex is
-- ieee.math_complex."+" -- a func_call bound to it -- as for an operator
-- of the design; so is `a * 2.0`, math_complex's "*" (complex, real).
-- `s = a` stays the predefined "=" of a record, which math_complex does not
-- declare for complex.
-- Oracle: nvc 1.23.1, with x = 3.0: o = 4.0, p = 4.0, e = false.
library ieee;
use ieee.math_real.all;
use ieee.math_complex.all;
entity cx is
  port (x : in real; o, p : out real; e : out boolean);
end;
architecture rtl of cx is
  constant a : complex := (1.0, 2.0);
  signal s, m : complex;
begin
  s <= a + complex'(x, 0.0);
  o <= s.re;
  m <= a * 2.0;
  p <= m.im;
  e <= s = a;
end;
