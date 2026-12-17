-- MixedLangCob sv_top_vhdl_clocked: a CLOCKED VHDL entity (rising_edge
-- process, synchronous reset and enable, a generic width) under an SV top.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity acc is
  generic (W : positive := 8);
  port (clk, rst, en : in  std_logic;
        d            : in  std_logic_vector(W-1 downto 0);
        q            : out std_logic_vector(W-1 downto 0);
        cnt          : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of acc is
  signal r : unsigned(W-1 downto 0) := (others => '0');
  signal c : unsigned(3 downto 0) := (others => '0');
begin
  process (clk) is
  begin
    if rising_edge(clk) then
      if rst = '1' then
        r <= (others => '0');
        c <= (others => '0');
      elsif en = '1' then
        r <= r + unsigned(d);
        c <= c + 1;
      end if;
    end if;
  end process;
  q   <= std_logic_vector(r);
  cnt <= std_logic_vector(c);
end architecture;
