-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/issue1264.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a MODE VIEW as the mode of a SIGNAL PARAMETER of a procedure
-- (`signal x : view stuff_target`, the 'converse alias of a view, and the
-- view itself), called as concurrent procedure calls: each procedure
-- drives the view's out element from its in element.  (Upstream's crash case passed the
-- controller view; the correct target view is used.)  The input comes from
-- an `in` port, and each check_<n> port is TRUE for every input.
package pkg is
  type stuff is record
    req: natural range 0 to 1000;
    resp: natural range 0 to 2000;
  end record;

  view stuff_controller of stuff is
    req: in;
    resp: out;
  end view;
  alias stuff_target is stuff_controller'converse;

end package;

use work.pkg.all;

entity issue1264 is
  port ( a : in natural range 0 to 1000 := 0;
         y_o : out natural;
         check_1, check_2 : out boolean );
end entity;

architecture test of issue1264 is
  procedure baz (
    signal x: view stuff_target
  ) is begin
    x.req <= x.resp / 2;
  end procedure;

  procedure qux (
    signal x: view stuff_controller;
    constant k : natural
  ) is begin
    x.resp <= x.req + k;
  end procedure;

  signal data, data2: stuff;
begin
  data.resp <= 2 * a;
  baz(data);
  data2.req <= a;
  qux(data2, 7);
  y_o <= data.req;
  check_1 <= data.req = a;
  check_2 <= data2.resp = a + 7;
end;
