-- MixedLangCob vhdl_top_sv_desc_array: a VHDL top binding signals of a
-- DESCENDING VHDL array type (array (3 downto 0) of
-- std_logic_vector(7 downto 0)) to an SV module's input and output ports
-- of that type, imported from the VHDL package: element i in VHDL is
-- element i in SV, in both directions.  check_1 is TRUE for every input.
-- Oracle: golden.vhd, sv_swap.sv written in VHDL, run under nvc
-- (--std=2019) with every check TRUE.
library ieee;
use ieee.std_logic_1164.all;
use work.lane_pkg.all;
entity vhdl_top_sv_desc_array is
  port (l0, l1, l2, l3 : in std_logic_vector(7 downto 0) := x"00";
        y0 : out std_logic_vector(7 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of vhdl_top_sv_desc_array is
  component sv_swap is
    port (a : in lanes_t; y : out lanes_t; hi, lo : out std_logic_vector(7 downto 0));
  end component;
  signal a, y : lanes_t;
  signal hi, lo : std_logic_vector(7 downto 0);
begin
  a(0) <= l0; a(1) <= l1; a(2) <= l2; a(3) <= l3;
  u : sv_swap port map (a => a, y => y, hi => hi, lo => lo);
  y0 <= y(0);
  check_1 <= hi = l3 and lo = l0
             and y(3) = l0 and y(2) = l1 and y(1) = l2 and y(0) = l3;
end architecture;
