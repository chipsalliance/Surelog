-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/view3.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a mode view of a record with an UNCONSTRAINED element
-- (b : bit_vector), constrained by the actual (rec_t(b(1 to 3))), passed
-- through a second entity whose ports use the same views.  The signals
-- the test drove are `in` ports and each upstream assertion is a
-- check_<n> port that is TRUE for every input value.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist,
-- because of a read_uhdm defect (the unconstrained element of a record port measures one
-- bit in the sub-entity).
package pack is
    type rec_t is record
        x, y : natural;
        b : bit_vector;
    end record;

    view in_view of rec_t is
        x : in;
        y : out;
        b : in;
    end view;

    alias out_view is in_view'converse;
end package;

-------------------------------------------------------------------------------

use work.pack.all;

entity sub is
    port ( i : view in_view; o : view out_view );
end entity;

architecture test of sub is
begin

    o.x <= i.x + 1;
    i.y <= o.y + 5;
    o.b <= not i.b;

end architecture;

-------------------------------------------------------------------------------

use work.pack.all;

entity sub2 is
    port ( i : view in_view; o : view out_view );
end entity;

architecture test of sub2 is
begin

    u: entity work.sub port map ( i, o );

end architecture;

-------------------------------------------------------------------------------

use work.pack.all;

entity view3 is
    port ( ix, oy : in natural range 0 to 1023 := 0;
           ib : in bit_vector(1 to 3) := "000";
           i_o, o_o : out rec_t(b(1 to 3));
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of view3 is
    signal i, o : rec_t(b(1 to 3));
begin

    i.x <= ix;
    o.y <= oy;
    i.b <= ib;

    u: entity work.sub2 port map (i, o);

    i_o <= i;
    o_o <= o;

    check_1 <= o.x = ix + 1;
    check_2 <= i.y = oy + 5;
    check_3 <= o.b = not ib;
    -- the upstream values
    check_4 <= (i = (7, 17, "101") and o = (8, 12, "010"))
                   when ix = 7 and oy = 12 and ib = "101" else
               (i = (0, 5, "000") and o = (1, 0, "111"))
                   when ix = 0 and oy = 0 and ib = "000" else
               true;

end architecture;
