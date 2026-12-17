-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/view6.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: mode views (and their 'converse) as the modes of PROCEDURE
-- signal formals, called as a CONCURRENT procedure call (u1) that
-- writes the out elements of both records.  The constants written by the
-- upstream update2 come from `in` ports, and each upstream assertion is a
-- check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_1 is not proven on read_uhdm's netlist: the
-- record aggregates (a, b + 5) are not extended to the field width (a
-- read_uhdm defect, not Surelog's).
package pack is
    type rec_t is record
        x, y : natural;
    end record;

    view in_view of rec_t is
        x : in;
        y : out;
    end view;

    view out_view of rec_t is
        x : out;
        y : in;
    end view;
end package;


use work.pack.all;

entity view6 is
    port ( a : in natural range 0 to 1000 := 7;
           b : in natural range 0 to 1000 := 12;
           ix, iy, ox, oy : out natural;
           check_1, check_2 : out boolean );
end entity;

architecture test of view6 is

    procedure update1 ( signal i : view in_view;
                        signal o : view out_view ) is
    begin
        o.x <= i.x + 1;
        i.y <= o.y + 5;
    end procedure;

    procedure update2 ( signal i : view in_view'converse;
                        signal o : view out_view'converse ) is
    begin
        i.x <= a;
        o.y <= b;
    end procedure;

    signal i, o : rec_t;
begin

    u1: update1(i, o);

    u2: process (a, b) is
    begin
        update2(i, o);
    end process;

    ix <= i.x;
    iy <= i.y;
    ox <= o.x;
    oy <= o.y;

    check_1 <= i = (a, b + 5) and o = (a + 1, b);
    -- the upstream values
    check_2 <= (i = (7, 17) and o = (8, 12)) or a /= 7 or b /= 12;

end architecture;
