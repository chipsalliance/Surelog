-- Oracle of sv_top_vhdl_cond_analysis: top.sv written in VHDL, run under
-- nvc.
-- nvc: crc.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;

entity sv_top_vhdl_cond_analysis_golden is
  port (d : in std_logic_vector(7 downto 0) := x"00";
        h8 : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_cond_analysis_golden is
  signal p8, p4 : std_logic;
  signal h8_i : std_logic_vector(7 downto 0);
  signal h4 : std_logic_vector(3 downto 0);
begin
  u8 : entity work.parity_mix port map (d => d, p => p8, h => h8_i);
  u4 : entity work.parity_mix generic map (SEED => 2, W => 4)
    port map (d => d(7 downto 4), p => p4, h => h4);
  h8 <= h8_i;
  check_1 <= p8 = xor d;
  check_2 <= p4 = xor d(7 downto 4);
  check_3 <= h8_i = ((d(2 downto 0) & d(7 downto 3)) xor x"05");
  check_4 <= h4 = ((d(5 downto 4) & d(7 downto 6)) xor "0010");
end architecture;
