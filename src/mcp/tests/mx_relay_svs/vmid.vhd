library ieee;
use ieee.std_logic_1164.all;

-- The VHDL middle of SV -> VHDL -> SV: relays its generic to the SV leaf.
entity vmid is
  generic (W : natural := 2);
  port (a : in std_logic_vector(W - 1 downto 0);
        y : out std_logic_vector(W - 1 downto 0));
end entity;

architecture rtl of vmid is
  component sleaf is
    generic (W : integer);
    port (a : in std_logic_vector(W - 1 downto 0);
          y : out std_logic_vector(W - 1 downto 0));
  end component;
begin
  u_leaf : sleaf generic map (W => W) port map (a => a, y => y);
end architecture;
