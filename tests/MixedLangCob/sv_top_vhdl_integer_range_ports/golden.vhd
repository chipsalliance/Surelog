-- Oracle of sv_top_vhdl_integer_range_ports: top.sv written in VHDL, run
-- under nvc.
-- nvc: rng.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_integer_range_ports_golden is
  port (sa : in std_logic_vector(3 downto 0) := x"0";
        ub : in std_logic_vector(3 downto 0) := x"0";
        s1_o : out integer;
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_integer_range_ports_golden is
  signal a : integer range -8 to 7;
  signal b : natural range 0 to 15;
  signal s1, s2 : integer range -16 to 23;
  signal d1, d2 : integer range -23 to 15;
  signal m1, m2 : natural range 0 to 8;
begin
  a <= to_integer(signed(sa));
  b <= to_integer(unsigned(ub));
  u1 : entity work.rng port map (a => a, b => b, s => s1, d => d1, m => m1);
  u2 : entity work.rng generic map (K => -4) port map (a => a, b => b, s => s2, d => d2, m => m2);
  s1_o <= s1;
  check_1 <= s1 = a + b + 1 and s2 = a + b - 4;
  check_2 <= d1 = a - b and d2 = d1;
  check_3 <= m1 = abs(a) and m2 = m1;
  check_4 <= (s1 < 0) = (a + b + 1 < 0);
end architecture;
