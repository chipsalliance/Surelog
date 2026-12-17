-- MixedLangCob sv_top_vhdl_two_libraries: entity `core` analyzed into the
-- library liba: an adder.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity core is
  port (a, b : in std_logic_vector(7 downto 0); y : out std_logic_vector(7 downto 0));
end entity;
architecture rtl of core is
begin
  y <= std_logic_vector(unsigned(a) + unsigned(b));
end architecture;
