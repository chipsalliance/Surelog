-- Oracle of vhdl_top_sv_desc_array: sv_swap.sv written in VHDL (as the
-- entity sv_swap), with top.vhd's architecture, run under nvc.
-- nvc: lane_pkg.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use work.lane_pkg.all;
entity sv_swap is
  port (a : in lanes_t; y : out lanes_t; hi, lo : out std_logic_vector(7 downto 0));
end entity;
architecture rtl of sv_swap is
begin
  y(3) <= a(0); y(2) <= a(1); y(1) <= a(2); y(0) <= a(3);
  hi <= a(3); lo <= a(0);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use work.lane_pkg.all;
entity vhdl_top_sv_desc_array_golden is
  port (l0, l1, l2, l3 : in std_logic_vector(7 downto 0) := x"00";
        y0 : out std_logic_vector(7 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of vhdl_top_sv_desc_array_golden is
  signal a, y : lanes_t;
  signal hi, lo : std_logic_vector(7 downto 0);
begin
  a(0) <= l0; a(1) <= l1; a(2) <= l2; a(3) <= l3;
  u : entity work.sv_swap port map (a => a, y => y, hi => hi, lo => lo);
  y0 <= y(0);
  check_1 <= hi = l3 and lo = l0
             and y(3) = l0 and y(2) = l1 and y(1) = l2 and y(0) = l3;
end architecture;
