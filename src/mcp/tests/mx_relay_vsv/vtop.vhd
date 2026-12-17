library ieee;
use ieee.std_logic_1164.all;

-- The VHDL top of VHDL -> SV -> VHDL.
entity vtop is
  generic (TW : natural := 6);
  port (a : in std_logic_vector(TW - 1 downto 0);
        y : out std_logic_vector(TW - 1 downto 0));
end entity;

architecture rtl of vtop is
  component smid is
    generic (W : integer);
    port (a : in std_logic_vector(W - 1 downto 0);
          y : out std_logic_vector(W - 1 downto 0));
  end component;
begin
  u_mid : smid generic map (W => TW) port map (a => a, y => y);
end architecture;
