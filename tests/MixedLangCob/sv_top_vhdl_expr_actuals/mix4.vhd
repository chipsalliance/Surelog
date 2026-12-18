-- MixedLangCob sv_top_vhdl_expr_actuals: the VHDL entity.  y is a xored
-- with b twice when s is set, z is b + 1.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity mix4 is
  port (a : in  std_logic_vector(7 downto 0);
        b : in  std_logic_vector(3 downto 0);
        s : in  std_logic;
        y : out std_logic_vector(7 downto 0);
        z : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of mix4 is
begin
  y <= a xor (b & b) when s = '1' else a;
  z <= std_logic_vector(unsigned(b) + 1);
end architecture;
