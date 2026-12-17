-- MixedLangCob sv_top_vhdl_two_libraries: a work entity instantiating
-- both `core` entities by their library-qualified names.
library ieee;
use ieee.std_logic_1164.all;
library liba, libb;
entity pair is
  port (a, b : in std_logic_vector(7 downto 0); s, x : out std_logic_vector(7 downto 0));
end entity;
architecture rtl of pair is
begin
  ua : entity liba.core port map (a => a, b => b, y => s);
  ub : entity libb.core port map (a => a, b => b, y => x);
end architecture;
