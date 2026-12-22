-- Oracle of sv_top_vhdl_integer64_ports: top.sv written in VHDL, run under nvc.
-- nvc: wide.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_integer64_ports_golden is
  port (a : in std_logic_vector(39 downto 0) := (others => '0');
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_integer64_ports_golden is
  constant G1 : integer := 2**36;
  constant G2 : integer := 2**37;
  constant G3 : integer := -2**40;
  signal ai : integer range 0 to 2**40 - 1;
  signal y1, y2, y3 : integer;
  signal h1 : integer range 0 to 2**30;
begin
  ai <= to_integer(unsigned(a));
  u1 : entity work.wide_add generic map (G => G1) port map (a => ai, y => y1, h => h1);
  u2 : entity work.wide_add generic map (G => G2) port map (a => ai, y => y2, h => open);
  u3 : entity work.wide_add generic map (G => G3) port map (a => ai, y => y3, h => open);
  check_1 <= y1 = G1 + ai;
  check_2 <= y2 - y1 = G1 and y3 = ai + G3;
  check_3 <= h1 = to_integer(unsigned(a(39 downto 10)));
end architecture;
