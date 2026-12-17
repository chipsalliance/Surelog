-- Oracle of vhdl_top_sv_signed_ports: sv_sat.sv written in VHDL (as the
-- entity sv_sat), with top.vhd, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_sat is
  port (a, b : in signed(7 downto 0);
        mx, half, sum : out signed(7 downto 0);
        lt : out std_logic);
end entity;

architecture rtl of sv_sat is
  signal s9 : signed(8 downto 0);
begin
  lt   <= '1' when a < b else '0';
  mx   <= a when a > b else b;
  half <= shift_right(a, 1);
  s9   <= resize(a, 9) + resize(b, 9);
  sum  <= to_signed(127, 8) when s9 > 127 else
          to_signed(-128, 8) when s9 < -128 else s9(7 downto 0);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_signed_ports_golden is
  port (a, b : in signed(7 downto 0) := x"00";
        s    : out signed(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_signed_ports_golden is
  signal mx, half, sum : signed(7 downto 0);
  signal lt : std_logic;
  signal s9 : signed(8 downto 0);
begin
  u : entity work.sv_sat port map (a => a, b => b, mx => mx, half => half, sum => sum, lt => lt);
  s <= sum;
  s9 <= resize(a, 9) + resize(b, 9);
  check_1 <= (lt = '1') = (a < b) and mx = maximum(a, b);
  check_2 <= half = shift_right(a, 1);
  check_3 <= sum = to_signed(127, 8) when s9 > 127 else
             sum = to_signed(-128, 8) when s9 < -128 else
             sum = s9(7 downto 0);
end architecture;
