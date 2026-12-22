-- Oracle of vhdl_top_sv_struct_individual: sv_side.sv written in VHDL,
-- under the top of top.vhd (as vhdl_top_sv_struct_individual_golden), run
-- under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;

package pair_pkg is
  type pair_t is record
    hi : std_logic_vector(7 downto 0);
    lo : std_logic_vector(3 downto 0);
    f  : std_logic;
  end record;
end package;

library ieee;
use ieee.std_logic_1164.all;
use work.pair_pkg.all;

entity sv_pair is
  port (i : in pair_t; o : out pair_t);
end entity;

architecture rtl of sv_pair is
begin
  o.hi <= (i.lo & i.lo) xor i.hi;
  o.lo <= i.hi(3 downto 0);
  o.f  <= not i.f;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use work.pair_pkg.all;

entity vhdl_top_sv_struct_individual_golden is
  port (a : in  std_logic_vector(7 downto 0) := x"00";
        b : in  std_logic_vector(3 downto 0) := x"0";
        e : in  std_logic := '0';
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_struct_individual_golden is
  signal q : std_logic_vector(7 downto 0);
  signal r : std_logic_vector(3 downto 0);
  signal g : std_logic;
  signal pi, po : pair_t;
begin
  u1 : entity work.sv_pair
    port map (i.hi => a, i.lo => b, i.f => e, o.hi => q, o.lo => r, o.f => g);
  pi.hi <= a;
  pi.lo <= b;
  pi.f <= e;
  u2 : entity work.sv_pair port map (i => pi, o => po);
  check_1 <= q = ((b & b) xor a) and r = a(3 downto 0) and g = not e;
  check_2 <= po.hi = q and po.lo = r and po.f = g;
  check_3 <= (q xor (b & b)) = a;
end architecture;
