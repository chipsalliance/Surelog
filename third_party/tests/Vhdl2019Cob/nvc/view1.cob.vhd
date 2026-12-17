-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/view1.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: mode views -- a record port whose elements
-- each have their own mode, through a `view` and its explicit converse.
-- The signals the test drove are `in` ports, the record signals are
-- observed through `out` ports, and each upstream assertion is a check_<n>
-- port that is TRUE for every input value.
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

-------------------------------------------------------------------------------

use work.pack.all;

entity sub is
    port ( i : view in_view; o : view out_view );
end entity;

architecture test of sub is
begin

    o.x <= i.x + 1;
    i.y <= o.y + 5;

end architecture;

-------------------------------------------------------------------------------

use work.pack.all;

entity view1 is
    port ( ix, oy : in natural range 0 to 1023 := 0;
           i_o, o_o : out rec_t;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of view1 is
    signal i, o : rec_t;
begin

    i.x <= ix;
    o.y <= oy;

    u: entity work.sub port map (i, o);

    i_o <= i;
    o_o <= o;

    -- the instance drives the elements its views make outputs
    check_1 <= o.x = ix + 1;
    check_2 <= i.y = oy + 5;
    -- the upstream values: i = (7, 17) and o = (8, 12) after i.x <= 7 and
    -- o.y <= 12, and i = (0, 5) and o = (1, 0) at the start
    check_3 <= (i = (7, 17) and o = (8, 12)) when ix = 7 and oy = 12 else
               (i = (0, 5) and o = (1, 0)) when ix = 0 and oy = 0 else
               true;

end architecture;
