-- Oracle of sv_top_vhdl_generics: top.sv written in VHDL, run under nvc.
-- nvc: gen_ent.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_generics_golden is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        y1, y2 : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3, check_4, check_5 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_generics_golden is
  signal b1, b2 : std_logic;
  signal l1, c1, l2, c2, y1_s, y2_s, e1, e2, d : std_logic_vector(7 downto 0);
  signal v1, v2 : std_logic_vector(3 downto 0);
begin
  u_set : entity work.gen_ent generic map (N => 5, B => true, S => "xyz", V => "1010")
    port map (x => x, y => y1_s, b_o => b1, s_len => l1, s_c => c1, v_o => v1);
  u_def : entity work.gen_ent
    port map (x => x, y => y2_s, b_o => b2, s_len => l2, s_c => c2, v_o => v2);
  y1 <= y1_s; y2 <= y2_s;
  e1 <= std_logic_vector(unsigned(x) + 5);
  e2 <= std_logic_vector(unsigned(x) + 1);
  check_1 <= y1_s = e1 and y2_s = e2;
  check_2 <= b1 = '1' and b2 = '0';
  check_3 <= unsigned(l1) = 3 and unsigned(c1) = 120 and unsigned(l2) = 2 and unsigned(c2) = 97;
  check_4 <= v1 = "1010" and v2 = "0000";
  d <= std_logic_vector(unsigned(y1_s) - unsigned(y2_s));
  check_5 <= d = x"04";
end architecture;
