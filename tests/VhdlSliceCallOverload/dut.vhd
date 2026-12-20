-- A call whose actual is a slice binds the overload of the slice's type,
-- also where the call is an operand of a relational operator
-- (chipsalliance/Surelog#4748): numeric_std resize / to_integer of a slice
-- of an unsigned and of a signed, of a port and of a variable.
-- nvc 1.23.1 --std=2019: every check_<n> is TRUE for every input.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity dut is
  port ( s : in unsigned(4 downto 0);
         t : in signed(4 downto 0);
         y : out unsigned(7 downto 0);
         check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;
architecture rtl of dut is
begin
  y <= resize(s(3 downto 0), 8);
  -- zero-extended: RESIZE [UNSIGNED, NATURAL]
  check_1 <= resize(s(3 downto 0), 8) = "0000" & s(3 downto 0);
  check_2 <= resize(s(3 downto 0), 8) = y;
  -- sign-extended: RESIZE [SIGNED, NATURAL]
  check_3 <= resize(t(3 downto 0), 8) = (t(3) & t(3) & t(3) & t(3) & t(3 downto 0));
  -- TO_INTEGER [UNSIGNED] of a slice is never negative.
  check_4 <= to_integer(s(4 downto 1)) >= 0 and
             to_integer(s(4 downto 1)) = to_integer(s) / 2;
  process (s)
    variable v : unsigned(4 downto 0);
  begin
    v := s;
    check_5 <= resize(v(3 downto 0), 6) < 16;
  end process;
end architecture;
