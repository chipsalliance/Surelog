-- uhdm2rtlil#2484: a concatenation is of the array type of its array
-- operands.  resize(u(b) & unsigned'("0"), 4), u returning UNSIGNED, is
-- numeric_std's UNSIGNED overload, as resize(unsigned'(b & '0'), 4) is.
-- nvc 1.23.1: y = z = "0010" for b = '1'.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity c is
  port (b : in std_logic; y, z : out std_logic_vector(3 downto 0));
end entity;

architecture a of c is
  function u(x : std_logic) return unsigned is
    variable r : unsigned(0 downto 0);
  begin
    r(0) := x;
    return r;
  end function;
begin
  y <= std_logic_vector(resize(u(b) & unsigned'("0"), 4));
  z <= std_logic_vector(resize(unsigned'(b & '0'), 4));
end architecture;
