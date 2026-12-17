-- MixedLangCob sv_vhdl_sv_vhdl_chain: a VHDL entity instantiating the
-- SystemVerilog module mid_sv through a component, twice, chained.
library ieee;
use ieee.std_logic_1164.all;

entity mid_vhd is
  generic (K : natural := 1);
  port (p : in  std_logic_vector(7 downto 0);
        q : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of mid_vhd is
  component mid_sv is
    generic (K : integer := 1);
    port (a : in std_logic_vector(7 downto 0); b : out std_logic_vector(7 downto 0));
  end component;
  signal m : std_logic_vector(7 downto 0);
begin
  u1 : mid_sv generic map (K => K) port map (a => p, b => m);
  u2 : mid_sv generic map (K => 2 * K) port map (a => m, b => q);
end architecture;
