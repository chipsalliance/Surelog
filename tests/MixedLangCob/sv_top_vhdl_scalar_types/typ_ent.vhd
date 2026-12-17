-- MixedLangCob sv_top_vhdl_scalar_types: a VHDL entity whose ports are
-- boolean, natural, positive, bit and std_ulogic -- the scalar types an
-- SV module most often binds -- with an array-of-record output.
library ieee;
use ieee.std_logic_1164.all;

package typ_pkg is
  type pair_t is record
    lo, hi : natural range 0 to 255;
  end record;
  type pair_arr is array (0 to 1) of pair_t;
end package;

library ieee;
use ieee.std_logic_1164.all;
use work.typ_pkg.all;

entity typ_ent is
  port (en   : in  boolean;
        n    : in  natural range 0 to 255;
        p    : in  positive range 1 to 255;
        b    : in  bit;
        u    : in  std_ulogic;
        gt   : out boolean;
        both : out bit;
        prs  : out pair_arr);
end entity;

architecture rtl of typ_ent is
begin
  gt <= en and n > p;
  both <= b and to_bit(u);
  prs(0) <= (lo => n, hi => p);
  prs(1) <= (lo => p, hi => n) when en else (lo => 0, hi => 0);
end architecture;
