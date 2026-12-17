-- MixedLangCob vhdl_top_sv_signed_ports: a VHDL top binding numeric_std
-- SIGNED signals to an SV module's `logic signed` ports, in and out, and
-- comparing what comes back with the same operations in VHDL: the sign
-- crosses the boundary in both directions.  Each check_<n> is TRUE for
-- every input value.
-- Oracle: golden.vhd, sv_sat.sv written in VHDL, run under nvc
-- (--std=2019) with every check TRUE.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_signed_ports is
  port (a, b : in signed(7 downto 0) := x"00";
        s    : out signed(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_signed_ports is
  component sv_sat is
    port (a, b : in signed(7 downto 0);
          mx, half, sum : out signed(7 downto 0);
          lt : out std_logic);
  end component;
  signal mx, half, sum : signed(7 downto 0);
  signal lt : std_logic;
  signal s9 : signed(8 downto 0);
begin
  u : sv_sat port map (a => a, b => b, mx => mx, half => half, sum => sum, lt => lt);
  s <= sum;
  s9 <= resize(a, 9) + resize(b, 9);
  check_1 <= (lt = '1') = (a < b) and mx = maximum(a, b);
  check_2 <= half = shift_right(a, 1);
  check_3 <= sum = to_signed(127, 8) when s9 > 127 else
             sum = to_signed(-128, 8) when s9 < -128 else
             sum = s9(7 downto 0);
end architecture;
