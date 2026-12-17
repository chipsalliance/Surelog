library ieee;
use ieee.std_logic_1164.all;

-- The VHDL leaf of VHDL -> SV -> VHDL.
entity vleaf is
  generic (W : natural := 2);
  port (a : in std_logic_vector(W - 1 downto 0);
        y : out std_logic_vector(W - 1 downto 0));
end entity;

architecture rtl of vleaf is
begin
  y <= not a;
end architecture;
