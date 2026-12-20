-- VHDL-2019 inferred constraints (LCS-2016-019, #4755): objects of an
-- unconstrained array type declared by an IEEE package (numeric_bit's
-- unsigned) take their constraint from their initial value -- a literal, a
-- concatenation with a literal, a qualified expression, a resize -- and so
-- do objects initialised from a named aggregate with a range choice (by
-- LRM 9.3.3.3 `(5 downto 0 => '0')` of an unconstrained type is 0 to 5).
-- Every check is TRUE.
library ieee;
use ieee.numeric_bit.all;
entity top is
  port ( d : in bit_vector(3 downto 0);
         check_1, check_2, check_3, check_4, check_5, check_6 : out boolean );
end entity;
architecture a of top is
  type uv is array (natural range <>) of bit;
  signal su : unsigned := unsigned'("11") & "0000";
  signal b1 : bit_vector := (5 downto 0 => '0');
  signal b2 : uv := (0 to 5 => '1');
  signal b3 : bit_vector := (2 => '1', 3 to 4 => '0', 5 => '1');
begin
  su <= unsigned(d & "00");
  b1 <= d & "00";
  b2 <= uv(d & "00");
  process (d) is
    variable u : unsigned := resize(unsigned'("11"), 6);
    variable w : unsigned := "11" & "0000";
  begin
    u := unsigned(d & "00");
    w := unsigned(d & "00");
    check_1 <= u'length = 6 and u'left = 5 and u = unsigned(d & "00");
    check_2 <= w'length = 6 and w'left = 0 and w = unsigned(d & "00");
  end process;
  check_3 <= su'length = 6 and su = unsigned(d & "00");
  check_4 <= b1'length = 6 and b1'left = 0 and b1 = d & "00";
  check_5 <= b2'length = 6 and b2 = uv(d & "00");
  check_6 <= b3'length = 4 and b3'left = 2 and b3'right = 5;
end architecture;
