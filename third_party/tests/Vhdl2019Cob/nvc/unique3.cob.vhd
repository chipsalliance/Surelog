-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/driver/unique3.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a BLOCK with a plain `out` port beside a MODE-VIEW port
-- (`v : view x_in_y_out of t_rec`), both associated POSITIONALLY
-- (`port map (s1, s2)`).  The record signal's in element x is driven
-- outside the block and its out element y inside it, so each element has
-- one driver.  The upstream block was empty and the signals were driven
-- by constants; here x and the block's results come from `in` ports, and
-- each check_<n> port is TRUE for every input.
entity unique3 is
  port ( a, b : in bit := '0';
         o1, o2 : out bit;
         check_1, check_2, check_3 : out boolean );
end entity;

architecture test of unique3 is
  type t_rec is record
    x, y : bit;
  end record;

  view x_in_y_out of t_rec is
    x : in;
    y : out;
  end view;

  signal s1 : bit;
  signal s2 : t_rec;
begin
  b1: block is
    port ( o : out bit; v : view x_in_y_out of t_rec; k : in bit );
    port map ( s1, s2, b );
  begin
    o <= v.x and k;
    v.y <= not v.x;
  end block;

  p2: s2.x <= a;

  o1 <= s1;
  o2 <= s2.y;
  check_1 <= s1 = (a and b);
  check_2 <= s2.y = not a;
  check_3 <= s2 = (a, not a);
end architecture;
