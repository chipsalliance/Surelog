-- MixedLangCob sv_top_vhdl_two_libraries: an entity of the SAME name
-- `core` analyzed into the library libb: an exclusive or.
library ieee;
use ieee.std_logic_1164.all;
entity core is
  port (a, b : in std_logic_vector(7 downto 0); y : out std_logic_vector(7 downto 0));
end entity;
architecture rtl of core is
begin
  y <= a xor b;
end architecture;
