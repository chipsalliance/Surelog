-- MixedLangCob sv_top_vhdl_lib_map: a work entity instantiating
-- mylib.sat by a selected entity name.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
library mylib;

entity wrap is
  port (a, b : in  std_logic_vector(7 downto 0);
        y    : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of wrap is
  signal r : unsigned(7 downto 0);
begin
  u : entity mylib.sat generic map (W => 8, LIM => 150)
      port map (a => unsigned(a), b => unsigned(b), y => r);
  y <= std_logic_vector(r);
end architecture;
