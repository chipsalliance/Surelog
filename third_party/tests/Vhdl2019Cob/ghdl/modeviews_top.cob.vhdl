-- Vhdl2019Cob: hand-written self-checking variant of
-- testsuite/pyunit/dom/examples/ModeViews.vhdl (GHDL testsuite,
-- GPL-2.0-or-later).
-- VHDL-2019: a MODE VIEW with several element names sharing one mode
-- (`a, b : out`) and a nested record element given a VIEW (`c : view
-- InnerView`), an entity with one port of the view and one of its
-- 'CONVERSE -- which also reverses the nested view -- and a procedure
-- whose signal formal is the view.  The upstream entity and procedure
-- were empty; here one instance drives the out side of each port from the
-- in side, two records cross through it in opposite directions, the data
-- comes from `in` ports, and each check_<n> port is TRUE for every input.
package ModeViews is
  type InnerRecord is record
    x : bit;
    y : bit;
  end record;

  type OuterRecord is record
    a : bit;
    b : bit;
    c : InnerRecord;
  end record;

  view InnerView of InnerRecord is
    x : out;
    y : in;
  end view;

  view OuterView of OuterRecord is
    a, b : out;
    c : view InnerView;
  end view;
end package ModeViews;

use work.ModeViews.all;

entity Consumer is
  port (
    p1 : view OuterView;
    p2 : view OuterView'converse
  );
end entity Consumer;

architecture rtl of Consumer is
  procedure proc (signal s : view OuterView; v : bit) is
  begin
    s.a <= v;
    s.b <= not v;
    s.c.x <= s.c.y xor v;
  end procedure;
begin
  -- p1: a, b and c.x are out, c.y is in.
  proc(p1, p1.c.y);
  -- p2 (converse): a, b and c.x are in, c.y is out.
  p2.c.y <= p2.a and p2.b and p2.c.x;
end architecture rtl;

use work.ModeViews.all;

entity modeviews_top is
  port ( i : in bit_vector(3 downto 0) := "0000";
         o : out bit_vector(3 downto 0);
         check_1, check_2, check_3 : out boolean );
end entity;

architecture test of modeviews_top is
  signal r1, r2 : OuterRecord;
begin
  r1.c.y <= i(0);
  r2.a <= i(1);
  r2.b <= i(2);
  r2.c.x <= i(3);

  u: entity work.Consumer port map (p1 => r1, p2 => r2);

  o <= r1.a & r1.b & r1.c.x & r2.c.y;
  check_1 <= r1.a = i(0) and r1.b = not i(0);
  check_2 <= r1.c.x = '0';
  check_3 <= r2.c.y = (i(1) and i(2) and i(3));
end architecture;
