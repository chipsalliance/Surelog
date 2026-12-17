library ieee;
use ieee.std_logic_1164.all;

-- A VHDL parent of an SV module: the reverse edit changes d => data to
-- d => backup in u_fast's port map.
entity vtop is
  generic (N : natural := 4);
  port (clk    : in std_logic;
        data   : in std_logic_vector(2*N - 1 downto 0);
        backup : in std_logic_vector(2*N - 1 downto 0);
        data4  : in std_logic_vector(3 downto 0);
        q8     : out std_logic_vector(2*N - 1 downto 0);
        q4     : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of vtop is
  component sreg is
    generic (W : integer);
    port (clk : in std_logic;
          d   : in std_logic_vector(W - 1 downto 0);
          q   : out std_logic_vector(W - 1 downto 0));
  end component;
begin
  u_fast : sreg generic map (W => 2*N) port map (clk => clk, d => data, q => q8);
  u_slow : sreg generic map (4) port map (clk, data4, q4);
end architecture;
