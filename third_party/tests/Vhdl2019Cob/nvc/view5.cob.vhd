-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/view5.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: an ARRAY mode view, `view (in_view) of rec_array_t(0 to 0)`:
-- every element of an array-of-records port takes the element modes of
-- the view.  The signals the test drove are `in` ports and each upstream
-- assertion is a check_<n> port that is TRUE for every input value.
package pack is
    type rec_t is record
        x, y : natural;
    end record;

    type rec_array_t is array (natural range <>) of rec_t;

    view in_view of rec_t is
        x : in;
        y : out;
    end view;

    alias out_view is in_view'converse;
end package;

-------------------------------------------------------------------------------

use work.pack.all;

entity sub is
    port ( i : view (in_view) of rec_array_t(0 to 0);
           o : view (out_view) of rec_array_t(0 to 0) );
end entity;

architecture test of sub is
begin

    o(0).x <= i(0).x + 1;
    i(0).y <= o(0).y + 5;

end architecture;

-------------------------------------------------------------------------------

use work.pack.all;

entity view5 is
    port ( ix, oy : in natural range 0 to 1023 := 0;
           i_o, o_o : out rec_array_t(0 to 0);
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of view5 is
    signal i, o : rec_array_t(0 to 0);
begin

    i(0).x <= ix;
    o(0).y <= oy;

    u: entity work.sub port map (i, o);

    i_o <= i;
    o_o <= o;

    check_1 <= o(0).x = ix + 1;
    check_2 <= i(0).y = oy + 5;
    -- the upstream values
    check_3 <= (i(0) = (7, 17) and o(0) = (8, 12)) when ix = 7 and oy = 12 else
               (i(0) = (0, 5) and o(0) = (1, 0)) when ix = 0 and oy = 0 else
               true;

end architecture;
