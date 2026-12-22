-- Oracle of sv_top_vhdl_seqblock_clocked: top.sv written in VHDL, run under nvc.
-- nvc: seq_core.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_seqblock_clocked_golden is
  port (clk : in std_logic := '0';
        a   : in std_logic_vector(7 downto 0) := x"00";
        check_1, check_2 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_seqblock_clocked_golden is
  signal r1 : std_logic_vector(8 downto 0);
  signal r3 : std_logic_vector(7 downto 0);
  signal aq, ap : std_logic_vector(7 downto 0) := x"00";
  signal v : boolean := false;
begin
  u : entity work.seq_core port map (clk => clk, a => a, r1 => r1, r3 => r3);
  process (clk) begin
    if rising_edge(clk) then
      aq <= a;
      ap <= aq;
      v <= true;
    end if;
  end process;
  check_1 <= not v or unsigned(r1) = 7 + resize(unsigned(aq), 9);
  check_2 <= not v or r3 = ap;
end architecture;
