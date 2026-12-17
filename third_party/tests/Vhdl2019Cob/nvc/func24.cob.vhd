-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/func24.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a function that knows its return size, used as an
-- ATTRIBUTE prefix (return_value'length) to size a numeric_std
-- conversion.  The value converted comes from an `in` port; the upstream
-- 42 is kept as one check.  check_<n> is TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist:
-- Surelog drops the return identifier and leaves the unconstrained type
-- in its place, so nothing sizes the result (#4631).
library ieee;
use ieee.numeric_std.all;

entity func24 is
  port ( n : in natural range 0 to 255 := 42;
         y : out unsigned(7 downto 0);
         check_1, check_2 : out boolean );
end entity;

architecture tb of func24 is
begin
  main: process (n)
    function meaning_of_life return return_value of unsigned is
    begin
      return to_unsigned(42, return_value'length);
    end function;

    function conv (x : natural) return return_value of unsigned is
    begin
      return to_unsigned(x, return_value'length);
    end function;

    variable the_answer : unsigned(7 downto 0);
    variable v : unsigned(7 downto 0);
  begin
    the_answer := meaning_of_life;
    check_1 <= the_answer = 42;
    v := conv(n);
    y <= v;
    check_2 <= to_integer(v) = n;
  end process;
end architecture;
