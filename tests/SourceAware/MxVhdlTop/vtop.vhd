-- vtop.vhd: VHDL parent of an SV child
library ieee;
use ieee.std_logic_1164.all;

entity vtop is
  port (clk          : in  std_logic;
        data, backup : in  std_logic_vector(7 downto 0);
        data4        : in  std_logic_vector(3 downto 0);
        q8           : out std_logic_vector(7 downto 0);
        q4           : out std_logic_vector(3 downto 0));
end entity vtop;

architecture rtl of vtop is
  component sreg is
    generic (W : natural := 4);
    port (clk : in std_logic;
          d   : in std_logic_vector(W - 1 downto 0);
          q   : out std_logic_vector(W - 1 downto 0));
  end component;
begin
  u_fast : sreg generic map (W => 8) port map (clk => clk, d => data, q => q8);
  u_slow : sreg port map (clk, data4, q4);
end architecture rtl;
