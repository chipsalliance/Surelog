-- MixedLangCob vhdl_top_sv_ascending_vector: a VHDL top whose ASCENDING
-- std_logic_vector(0 to 7) signals are bound to an SV module's descending
-- logic [7:0] ports, through a component (declared ascending and
-- descending) and by entity instantiation.  Association is by position:
-- VHDL's leftmost element a(0) is SV's a[7].  Each check_<n> output is
-- TRUE for every input value.
-- Oracle: golden.vhd, the same top with sv_swap written in VHDL, run under
-- nvc (--std=2019) with every check TRUE.
library ieee;
use ieee.std_logic_1164.all;

entity vhdl_top_sv_ascending_vector is
  port (a : in  std_logic_vector(0 to 7);
        y : out std_logic_vector(0 to 7);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_ascending_vector is
  component sv_swap is
    port (a   : in  std_logic_vector(7 downto 0);
          y   : out std_logic_vector(7 downto 0);
          msb : out std_logic;
          lsb : out std_logic);
  end component;
  signal y1, y2 : std_logic_vector(0 to 7);
  signal m1, l1, m2, l2 : std_logic;
begin
  u1 : sv_swap port map (a => a, y => y1, msb => m1, lsb => l1);
  u2 : entity work.sv_swap port map (a => a, y => y2, msb => m2, lsb => l2);
  y <= y1;
  check_1 <= m1 = a(0) and l1 = a(7);
  check_2 <= y1 = a(4 to 7) & a(0 to 3);
  check_3 <= m2 = a(0) and l2 = a(7);
  check_4 <= y2 = y1 and y1(0) = a(4);
end architecture;
