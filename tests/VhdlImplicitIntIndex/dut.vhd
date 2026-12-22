-- #4806: a signal or a variable of the predefined INTEGER, NATURAL or
-- POSITIVE declared without an initial value starts at T'left
-- (integer'low, 0, 1).
-- #4807: 'length (and 'left, ...) of a subtype declared x'index or
-- x'subtype, x an unconstrained formal, is x's, per call.
library ieee; use ieee.std_logic_1164.all;
entity dut is
  port ( a : in std_logic_vector(15 to 20) := "010110";
         b : in bit_vector(7 downto 4) := "0110";
         check_1, check_2, check_3, check_4, check_5, check_6,
         check_7 : out boolean );
end entity;
architecture t of dut is
  signal sn : natural;
  signal sj : integer;
  function len (x : std_logic_vector) return natural is
    subtype idx is x'index;
  begin
    return idx'length;
  end function;
  function lft (x : bit_vector) return integer is
    subtype idx is x'index;
    subtype st is x'subtype;
  begin
    return idx'left * 100 + st'right * 10 + st'length;
  end function;
begin
  process (a) is
    variable n : natural;
    variable j : integer;
    variable p : positive;
  begin
    check_1 <= n = 0;
    check_2 <= j = integer'low;
    check_3 <= p = 1;
  end process;
  check_4 <= sn = 0 and sj = integer'low;
  check_5 <= len(a) = 6;
  check_6 <= len(a(16 to 18)) = 3;
  check_7 <= lft(b) = 744;
end architecture;
