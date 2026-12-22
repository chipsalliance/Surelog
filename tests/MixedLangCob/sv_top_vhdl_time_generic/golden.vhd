-- Oracle of sv_top_vhdl_time_generic: top.sv written in VHDL, run under nvc.
-- nvc: time_div.vhd golden.vhd
library ieee;
use ieee.numeric_std.all;

entity sv_top_vhdl_time_generic_golden is
  port (check_1, check_2, check_3, check_4, check_5 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_time_generic_golden is
  signal n1, w1, n2, w2, n3, w3, n4, w4, n5, w5 : unsigned(15 downto 0);
begin
  u_lit : entity work.time_div generic map (PERIOD => 120 ns)
    port map (n => n1, w => w1);
  u_us : entity work.time_div generic map (PERIOD => 1.5 us)
    port map (n => n2, w => w2);
  u_int : entity work.time_div generic map (PERIOD => 120 ns)
    port map (n => n3, w => w3);
  u_def : entity work.time_div port map (n => n4, w => w4);
  u_sub : entity work.time_div generic map (PERIOD => 500 * 100 ps)
    port map (n => n5, w => w5);
  check_1 <= n1 = 120 and w1 = 12;
  check_2 <= n2 = 1500 and w2 = 150;
  check_3 <= n3 = 120 and w3 = 12;
  check_4 <= n4 = 40 and w4 = 4;
  check_5 <= n5 = 50 and w5 = 5;
end architecture;
