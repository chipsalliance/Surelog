-- Oracle of sv_top_vhdl_positional: top.sv written in VHDL, run under nvc.
-- nvc: mac.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity sv_top_vhdl_positional_golden is
  port (a, b, c : in std_logic_vector(5 downto 0) := "000000";
        y1, y2 : out std_logic_vector(5 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_positional_golden is
  signal r1, r2 : std_logic_vector(5 downto 0);
  signal m, e1, e2 : unsigned(5 downto 0);
  signal pm : unsigned(11 downto 0);
begin
  u1 : entity work.mac generic map (6, 3) port map (a, b, c, r1);
  u2 : entity work.mac generic map (6, 0, true) port map (a, b, c, r2);
  y1 <= r1; y2 <= r2;
  pm <= unsigned(a) * unsigned(b);
  m <= pm(5 downto 0);
  e1 <= m + unsigned(c) + 3;
  e2 <= 0 - (m + unsigned(c));
  check_1 <= unsigned(r1) = e1 and unsigned(r2) = e2;
end architecture;
