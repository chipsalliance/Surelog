-- A VHDL register, instantiated from SystemVerilog.
library ieee;
use ieee.std_logic_1164.all;
use work.mix_pkg.all;

entity vreg is
  generic (W : natural := 4);
  port (clk : in  std_logic;
        d   : in  std_logic_vector(W - 1 downto 0);
        q   : out std_logic_vector(W - 1 downto 0);
        z   : out std_logic);
end entity;

architecture rtl of vreg is
begin
  process(clk)
  begin
    if rising_edge(clk) then
      q <= d;
    end if;
  end process;
  -- The MSB, through the package constant (RESET_VAL is '0').
  z <= d(W - 1) xor RESET_VAL;
end architecture;
