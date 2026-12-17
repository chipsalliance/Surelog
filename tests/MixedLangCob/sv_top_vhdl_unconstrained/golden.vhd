-- Oracle of sv_top_vhdl_unconstrained: top.sv written in VHDL, run under nvc.
-- nvc: uc_ent.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_unconstrained_golden is
  port (d12 : in std_logic_vector(11 downto 0) := x"000";
        d5  : in std_logic_vector(4 downto 0) := "00000";
        q12 : out std_logic_vector(11 downto 0);
        q5  : out std_logic_vector(4 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_unconstrained_golden is
  signal q12_s : std_logic_vector(11 downto 0);
  signal q5_s  : std_logic_vector(4 downto 0);
  signal l12, l5 : std_logic_vector(7 downto 0);
  signal m12, m5 : std_logic;
begin
  u12 : entity work.uc_ent port map (d => d12, q => q12_s, len => l12, msb => m12);
  u5  : entity work.uc_ent port map (d => d5, q => q5_s, len => l5, msb => m5);
  q12 <= q12_s;
  q5 <= q5_s;
  check_1 <= q12_s = not d12 and q5_s = not d5;
  check_2 <= l12 = x"0C" and l5 = x"05";
  check_3 <= m12 = d12(11) and m5 = d5(4);
end architecture;
