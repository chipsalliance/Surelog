-- A VHDL entity whose TIME generic reaches logic divided by time literals:
-- n is PERIOD in ns, w the length of a vector PERIOD / 10 ns long.
library ieee;
use ieee.numeric_std.all;

entity time_div is
  generic (PERIOD : time := 40 ns);
  port (n : out unsigned(15 downto 0);
        w : out unsigned(15 downto 0));
end entity;

architecture rtl of time_div is
  constant N_NS : natural := PERIOD / 1 ns;
  signal s : bit_vector(PERIOD / 10 ns downto 1);
begin
  n <= to_unsigned(N_NS, 16);
  w <= to_unsigned(s'length, 16);
end architecture;
