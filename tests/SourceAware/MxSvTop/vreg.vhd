-- vreg.vhd: the VHDL child of the u_fast example
library ieee;
use ieee.std_logic_1164.all;

entity vreg is
  generic (W : natural := 4);
  port (clk : in  std_logic;
        d   : in  std_logic_vector(W - 1 downto 0);
        q   : out std_logic_vector(W - 1 downto 0));
end entity vreg;

architecture rtl of vreg is
begin
  process (clk) begin
    if rising_edge(clk) then
      q <= d;
    end if;
  end process;
end architecture rtl;
