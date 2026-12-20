-- Oracle of sv_top_vhdl_view_buffer: top.sv written in VHDL, run under
-- nvc.
-- nvc: acc_core.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.acc_pkg.all;
entity sv_top_vhdl_view_buffer_golden is
  port (d : in std_logic_vector(3 downto 0) := x"0";
        sum_o : out std_logic_vector(5 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_view_buffer_golden is
  signal s : acc_t;
begin
  s.d <= d;
  u : entity work.acc_core port map (p => s);
  sum_o <= s.sum;
  check_1 <= s.cnt = d & '0';
  check_2 <= s.flag = d(3);
  check_3 <= unsigned(s.sum) = unsigned("0" & d & "0") + unsigned'("" & d(3));
end architecture;
