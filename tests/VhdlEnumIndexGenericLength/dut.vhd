-- 'length of a generic of an unconstrained array type indexed by an
-- enumeration, folded in the instance under -synth (chipsalliance/Surelog
-- #4749): an array type of a package indexed by an enumeration, by a
-- subtype of one (the bounds start at the subtype's left), and an array
-- type that is itself a generic type indexed by a generic discrete type.
-- nvc 1.23.1 --std=2019: every check_<n> is TRUE; len_1 = 4, len_2 = 3,
-- left_2 = 1 (green'pos), len_3 = 4.
package enum_len_pkg is
  type color is (red, green, blue, white);
  subtype warm is color range green to white;
  type bvc is array (color range <>) of bit;
  type wvc is array (warm range <>) of bit;
end package;

use work.enum_len_pkg.all;
entity enum_len_sub is
  generic ( C : bvc; W : wvc );
  port ( len_c, len_w, left_w : out natural; w0 : out bit );
end entity;
architecture a of enum_len_sub is
begin
  len_c <= C'length;
  len_w <= W'length;
  left_w <= color'pos(W'left);
  w0 <= W(green);
end architecture;

entity enum_len_gen is
  generic ( type t3 is (<>); type t7 is array (t3 range <>) of bit; C : t7 );
  port ( len : out natural );
end entity;
architecture a of enum_len_gen is
begin
  len <= C'length;
end architecture;

use work.enum_len_pkg.all;
entity dut is
  port ( len_1, len_2, left_2, len_3 : out natural;
         check_1, check_2, check_3, check_4 : out boolean );
end entity;
architecture a of dut is
  signal l1, l2, lf2, l3 : natural;
  signal w0 : bit;
begin
  u1: entity work.enum_len_sub generic map (C => "0101", W => "100")
    port map (len_c => l1, len_w => l2, left_w => lf2, w0 => w0);
  u3: entity work.enum_len_gen generic map (t3 => color, t7 => bvc, C => "0110")
    port map (len => l3);
  len_1 <= l1;
  len_2 <= l2;
  left_2 <= lf2;
  len_3 <= l3;
  check_1 <= l1 = 4;
  check_2 <= l2 = 3 and lf2 = 1 and w0 = '1';
  check_3 <= l3 = 4;
  check_4 <= l1 + l2 + l3 = 11;
end architecture;
