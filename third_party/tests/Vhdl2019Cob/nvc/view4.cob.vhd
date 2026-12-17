-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/view4.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a mode view whose element is itself a mode view
-- (z : view vec_in_view), with an `inout` element of a resolved subtype
-- (`subtype rbit_vector is (resolved) bit_vector`, an element resolution
-- function), and 'converse applied to the nested view.  The signals the
-- test drove are `in` ports and each upstream assertion is a check_<n>
-- port that is TRUE for every input value.
package pack is
    function resolved (x : bit_vector) return bit;

    subtype rbit_vector is (resolved) bit_vector;

    type vec_t is record
        p : bit_vector(1 to 3);
        q : rbit_vector(1 to 3);
    end record;

    view vec_in_view of vec_t is
        p : in;
        q : inout;
    end view;

    type rec_t is record
        x, y : natural;
        z : vec_t;
    end record;

    view in_view of rec_t is
        x : in;
        y : out;
        z : view vec_in_view;
    end view;

    alias out_view is in_view'converse;
end package;

package body pack is
    function resolved (x : bit_vector) return bit is
        variable r : bit := '0';
    begin
        for i in x'range loop
            r := r or x(i);
        end loop;
        return r;
    end function;
end package body;

-------------------------------------------------------------------------------

use work.pack.all;

entity sub is
    port ( i : view in_view; o : view out_view );
end entity;

architecture test of sub is
    function "not" (v : vec_t) return vec_t is
    begin
        return (not v.p, not v.q);
    end function;
begin

    o.x <= i.x + 1;
    i.y <= o.y + 5;
    o.z <= not i.z;

end architecture;

-------------------------------------------------------------------------------

use work.pack.all;

entity view4 is
    port ( ix, oy : in natural range 0 to 1023 := 0;
           ip, iq : in bit_vector(1 to 3) := "000";
           i_o, o_o : out rec_t;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of view4 is
    signal i, o : rec_t;
begin

    i.x <= ix;
    o.y <= oy;
    i.z.p <= ip;
    i.z.q <= iq;

    u: entity work.sub port map (i, o);

    i_o <= i;
    o_o <= o;

    check_1 <= o.x = ix + 1;
    check_2 <= i.y = oy + 5;
    -- i.z.q is the only driver of that element: the resolution of one
    -- source is the source
    check_3 <= o.z = (not ip, not iq) and i.z = (ip, iq);
    -- the upstream values
    check_4 <= (i = (7, 17, ("101", "001")) and o = (8, 12, ("010", "110")))
                   when ix = 7 and oy = 12 and ip = "101" and iq = "001" else
               (i = (0, 5, ("000", "000")) and o = (1, 0, ("111", "111")))
                   when ix = 0 and oy = 0 and ip = "000" and iq = "000" else
               true;

end architecture;
