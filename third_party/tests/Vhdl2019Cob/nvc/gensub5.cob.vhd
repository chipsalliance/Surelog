-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/gensub5.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a generic subprogram whose formal list is introduced by the
-- `parameter` keyword (`function f generic (...) parameter (value : t;
-- sfmt : string := "s") return string`), with a generic to_string
-- defaulted by box and bound to a user to_string over an enumeration;
-- the instance reuses the generic's own name (`function f is new f`).
-- The enumeration value comes from an `in` port; each upstream assertion
-- is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: the
-- 'length of f(st), a string built from state_t'image of the run-time
-- value st, is an unsupported attribute_name, read as an empty operand
-- (uhdm2rtlil #2393; checks 1 and 2 prove since #2358).
entity gensub5 is
    port ( k : in natural range 0 to 3 := 0;
           len_o : out natural;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of gensub5 is
    function f
        generic (type t; function to_string(x : t) return string is <>)
        parameter (value : t; sfmt : string := "s")
        return string
    is
    begin
        return to_string(value) & sfmt;
    end function;

    type state_t is (IDLE, CHECKING, FOO, BAR);

    function to_string(x : state_t) return string is
    begin
        return state_t'image(x);
    end function;

    function f is new f generic map (t => state_t);

    signal st : state_t;
begin
    st <= state_t'val(k);
    len_o <= f(st)'length;
    check_1 <= f(idle) = "idles";
    check_2 <= f(foo) = "foos";
    -- length of the image plus the default suffix
    check_3 <= f(st)'length = state_t'image(st)'length + 1
               and f(st, "xy")'length = state_t'image(st)'length + 2;
end architecture;
