-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.3, LCS-2016-059).
-- VHDL-2019: a generic ARRAY TYPE whose INDEX is a DISCRETE TYPE CLASS and
-- whose element is an INTEGER TYPE CLASS (`type A is array (type is (<>))
-- of type is range <>`), on generic functions instantiated with arrays
-- indexed by an ENUMERATION (all of it, and a subrange of it) and by an
-- integer range: the function walks v'range, reads v'left / v'right /
-- v'length, and indexes v with values of the anonymous index type.  The
-- data comes from `in` ports; each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_1, check_2 and check_4 are not proven on
-- read_uhdm's netlist: weighted's loop, `k := k + 1; s := s + k * ...`,
-- reads a stale k (uhdm2rtlil #2399).
package lrm_array_discrete_index_pkg is
    type colour is (red, green, blue, white);
    subtype rgb is colour range red to blue;
    type by_colour is array (colour) of integer;
    type by_rgb is array (rgb) of integer;
    type by_int is array (2 to 4) of integer;
end package;

use work.lrm_array_discrete_index_pkg.all;

entity lrm_array_discrete_index is
    port ( a : in integer range -100 to 100 := 7;
           b : in integer range -100 to 100 := -3;
           c : in integer range -100 to 100 := 50;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_array_discrete_index is
    function weighted generic (type A is array (type is (<>)) of type is range <>)
        parameter (v : A) return integer is
        variable s, k : integer := 0;
    begin
        for i in v'range loop
            k := k + 1;
            s := s + k * integer(v(i));
        end loop;
        return s;
    end function;

    function ends generic (type A is array (type is (<>)) of type is range <>)
        parameter (v : A) return integer is
    begin
        return integer(v(v'left)) - integer(v(v'right)) + v'length;
    end function;

    function weighted_c is new weighted generic map (A => by_colour);
    function weighted_r is new weighted generic map (A => by_rgb);
    function weighted_i is new weighted generic map (A => by_int);
    function ends_c is new ends generic map (A => by_colour);
    function ends_r is new ends generic map (A => by_rgb);

    signal vc : by_colour := (others => 0);
    signal vr : by_rgb := (others => 0);
begin
    vc <= (red => a, green => b, blue => c, white => 1);
    vr <= (a, b, c);
    check_1 <= weighted_c(vc) = a + 2 * b + 3 * c + 4;
    check_2 <= weighted_r(vr) = a + 2 * b + 3 * c and weighted_i((c, b, a)) = c + 2 * b + 3 * a;
    check_3 <= ends_c(vc) = a - 1 + 4 and ends_r(vr) = a - c + 3;
    check_4 <= weighted_c((others => 2)) = 20 and ends_r((1, 2, 3)) = 1;
end architecture;
