library ieee;
use ieee.std_logic_1164.all;

-- The VHDL top: a named and a positional instance, a for-generate.
entity top is
  port (clk    : in std_logic;
        data   : in std_logic_vector(7 downto 0);
        backup : in std_logic_vector(7 downto 0);
        data4  : in std_logic_vector(3 downto 0);
        q8     : out std_logic_vector(7 downto 0);
        q4     : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of top is
  signal mixed : std_logic_vector(7 downto 0);
begin
  mixed <= data xor backup;
  u_fast : entity work.leaf generic map (W => 8)
    port map (clk => clk, d => data, q => q8);
  u_slow : entity work.leaf port map (clk, data4, q4);
end architecture;
