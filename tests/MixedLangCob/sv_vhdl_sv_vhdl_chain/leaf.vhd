-- MixedLangCob sv_vhdl_sv_vhdl_chain: the VHDL leaf, three language
-- crossings below the SystemVerilog top.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity leaf is
  generic (K : natural := 1);
  port (x : in  std_logic_vector(7 downto 0);
        y : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of leaf is
begin
  y <= std_logic_vector(unsigned(x) + K);
end architecture;
