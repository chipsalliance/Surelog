-- MixedLangCob sv_top_vhdl_seqblock_clocked: the VHDL side, a clocked
-- process whose VHDL-2019 sequential blocks re-elaborate their variables on
-- every edge, next to a process variable that keeps its value (a register).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity seq_core is
  port (clk : in  std_logic;
        a   : in  std_logic_vector(7 downto 0);
        r1  : out std_logic_vector(8 downto 0);
        r3  : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of seq_core is
begin
  process (clk) is
    variable last : unsigned(7 downto 0) := (others => '0');
  begin
    if rising_edge(clk) then
      block is
        variable t : unsigned(8 downto 0) := to_unsigned(7, 9);
      begin
        t := t + unsigned(a);
        r1 <= std_logic_vector(t);
        block is
          variable t : unsigned(7 downto 0) := last;
        begin
          r3 <= std_logic_vector(t);
        end block;
        last := unsigned(a);
      end block;
    end if;
  end process;
end architecture;
