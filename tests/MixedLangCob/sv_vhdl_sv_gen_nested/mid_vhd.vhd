-- MixedLangCob sv_vhdl_sv_gen_nested: a VHDL entity whose for generate
-- instantiates the SV module mid_sv once per lane, the SV parameter set
-- from the generate index, and an if generate that adds one more lane
-- when its generic asks for it.
library ieee;
use ieee.std_logic_1164.all;

entity mid_vhd is
  generic (N : natural := 2; EXTRA : boolean := false);
  port (a : in  std_logic_vector(8 * N - 1 downto 0);
        y : out std_logic_vector(8 * N - 1 downto 0);
        e : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of mid_vhd is
  component mid_sv is
    generic (IDX : integer := 0);
    port (a : in std_logic_vector(7 downto 0); y : out std_logic_vector(7 downto 0));
  end component;
begin
  lanes : for i in 0 to N - 1 generate
    u : mid_sv generic map (IDX => i)
      port map (a => a(8 * i + 7 downto 8 * i), y => y(8 * i + 7 downto 8 * i));
  end generate;
  ex : if EXTRA generate
    u : mid_sv generic map (IDX => N)
      port map (a => a(7 downto 0), y => e);
  else generate
    e <= (others => '0');
  end generate;
end architecture;
