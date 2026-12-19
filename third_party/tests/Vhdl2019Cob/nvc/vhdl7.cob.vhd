-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/dump/vhdl7.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a BLOCK with two MODE-VIEW ports of a record of INTEGER
-- elements, one `view source` and one `view source'converse` (the view
-- named without its record type), associated positionally with two
-- record signals.  In the block the source port drives y from x and the
-- converse port drives x from y.  The upstream block was empty; here the
-- values come from `in` ports, and each check_<n> port is TRUE for every
-- input.
entity vhdl7 is
  port ( a : in integer range -100 to 100 := 0;
         b : in integer range 0 to 50 := 0;
         r1, r2 : out integer;
         check_1, check_2, check_3 : out boolean );
end entity;

architecture test of vhdl7 is
  type t_rec is record
    x, y : integer;
  end record;

  view source of t_rec is
    x : in;
    y : out;
  end view;

  signal x, y : t_rec := (0, 0);
begin
  x.x <= a;
  y.y <= b;

  blk: block is
    port ( p1 : view source;
           p2 : view source'converse );
    port map ( x, y );
  begin
    p1.y <= p1.x * 2 + 1;
    p2.x <= p2.y - 7;
  end block;

  r1 <= x.y;
  r2 <= y.x;
  check_1 <= x.y = 2 * a + 1;
  check_2 <= y.x = b - 7;
  check_3 <= x = (a, 2 * a + 1) and y = (b - 7, b);
end architecture;
