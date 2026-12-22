-- MixedLangCob vhdl_top_sv_struct_individual: a VHDL top associating a
-- SystemVerilog module's struct ports INDIVIDUALLY, element by element
-- (`i.hi => a, i.lo => b, i.f => e, o.hi => q, ...`), with signals that are
-- not of the struct type, next to an instance whose ports take whole
-- record signals.  Each check_<n> port is TRUE for every input value.
-- Oracle: golden.vhd, the SystemVerilog package and module written in
-- VHDL (the struct as a record), run under nvc (--std=2019) with every
-- check TRUE.
library ieee;
use ieee.std_logic_1164.all;
use work.pair_pkg.all;

entity vhdl_top_sv_struct_individual is
  port (a : in  std_logic_vector(7 downto 0) := x"00";
        b : in  std_logic_vector(3 downto 0) := x"0";
        e : in  std_logic := '0';
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_struct_individual is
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
