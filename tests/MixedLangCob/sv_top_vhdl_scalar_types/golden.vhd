-- Oracle of sv_top_vhdl_scalar_types: top.sv written in VHDL, run under nvc.
-- nvc: typ_ent.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.typ_pkg.all;

entity sv_top_vhdl_scalar_types_golden is
  port (en : in std_logic := '0';
        n, p : in std_logic_vector(7 downto 0) := x"00";
        b, u : in std_logic := '0';
        gt, both : out std_logic;
        check_1 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_scalar_types_golden is
  signal gt_b : boolean;
  signal both_b : bit;
  signal prs : pair_arr;
  signal ni, pi, e1lo, e1hi : natural range 0 to 255;
begin
  e1lo <= pi when en = '1' else 0;
  e1hi <= ni when en = '1' else 0;
  ni <= to_integer(unsigned(n));
  pi <= 1 when unsigned(p) = 0 else to_integer(unsigned(p));
  i_typ : entity work.typ_ent
    port map (en => en = '1', n => ni, p => pi, b => to_bit(b), u => u,
              gt => gt_b, both => both_b, prs => prs);
  gt <= '1' when gt_b else '0';
  both <= to_stdulogic(both_b);
  check_1 <= gt_b = (en = '1' and ni > pi) and both_b = (to_bit(b) and to_bit(u))
             and prs(0).lo = ni and prs(0).hi = pi
             and prs(1).lo = e1lo and prs(1).hi = e1hi;
end architecture;
