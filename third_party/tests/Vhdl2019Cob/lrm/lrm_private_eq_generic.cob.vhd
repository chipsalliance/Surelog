-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.3, 6.5.4, LCS-2016-059).
-- VHDL-2019: a generic function over a PRIVATE TYPE CLASS (`type T is
-- private`) and an array of it (`type A is array (natural range <>) of
-- T`), whose interface subprogram `function "=" (l, r : T) return boolean
-- is <>` defaults to the "=" visible where the function is instantiated:
-- the predefined "=" of one record type, and a USER-DEFINED "=" of another
-- record type, declared in its package, that ignores a tag element.  The
-- data comes from `in` ports; each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_3 and check_4 are not proven on read_uhdm's
-- netlist: in count_tg, v(i) = k (an element of the generic array type A)
-- is emitted as the predefined equality, not the user "=" of tagged_t
-- that the box default names (Surelog #4808).
package lrm_private_eq_generic_pkg is
    type pt is record
        x, y : integer range 0 to 15;
    end record;
    type pt_arr is array (natural range <>) of pt;

    type tagged_t is record
        val : integer range 0 to 255;
        tag : bit;
    end record;
    type tagged_arr is array (natural range <>) of tagged_t;
    function "=" (l, r : tagged_t) return boolean;
end package;

package body lrm_private_eq_generic_pkg is
    function "=" (l, r : tagged_t) return boolean is
    begin
        return l.val = r.val;
    end function;
end package body;

use work.lrm_private_eq_generic_pkg.all;

entity lrm_private_eq_generic is
    port ( a : in integer range 0 to 15 := 3;
           b : in integer range 0 to 15 := 9;
           t : in bit_vector(0 to 3) := "0110";
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_private_eq_generic is
    function count
        generic ( type T is private;
                  type A is array (natural range <>) of T;
                  function "=" (l, r : T) return boolean is <> )
        parameter ( v : A; k : T ) return natural is
        variable n : natural := 0;
    begin
        for i in v'range loop
            if v(i) = k then n := n + 1; end if;
        end loop;
        return n;
    end function;

    function count_pt is new count generic map (T => pt, A => pt_arr);
    function count_tg is new count generic map (T => tagged_t, A => tagged_arr);

    function b2n (x : boolean) return natural is
    begin
        if x then return 1; end if;
        return 0;
    end function;

    signal pv : pt_arr(0 to 3);
    signal tv : tagged_arr(0 to 3);
begin
    pv <= ((a, b), (a, a), (b, a), (a, b));
    tv <= ((a * 16, t(0)), (a * 16, t(1)), (b * 16, t(2)), (a * 16 + 1, t(3)));

    check_1 <= count_pt(pv, (a, b)) = 2 + b2n(a = b) * 2;
    check_2 <= count_pt(pv, (b, a)) = 1 + 3 * b2n(a = b);
    check_3 <= count_tg(tv, (a * 16, '1')) = 2 + b2n(a = b);
    check_4 <= count_tg(tv, (a * 16 + 1, '0')) = 1 and count_pt(pv, (15, 15)) <= 4;
end architecture;
