-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/func23.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a function that knows its return size, for a RECORD with an
-- unconstrained element (`function iota return result_t of rec_t`, the
-- element's range taken from each call's target).  An `in` port selects
-- an element of each result, and the upstream assertions are check_<n>
-- ports, TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist:
-- Surelog drops the return identifier and leaves the unconstrained type
-- in its place, so nothing sizes the result (#4631).
entity func23 is
    port ( sel1 : in integer range 1 to 5 := 1;
           sel2 : in integer range 7 to 12 := 7;
           y1, y2 : out integer;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of func23 is

    type rec_t is record
        f : integer_vector;
    end record;

    function iota return result_t of rec_t is
        variable result : result_t;
        variable counter : natural;
    begin
        for i in result.f'range loop
            result.f(i) := counter;
            counter := counter + 1;
        end loop;
        return result;
    end function;

    signal s1 : rec_t(f(1 to 5));
    signal s2 : rec_t(f(6 to 6));

begin

    p1: process (sel2) is
        variable v1 : rec_t(f(1 to 3));
        variable v2 : rec_t(f(7 to 12));
    begin
        v1 := iota;
        check_1 <= v1.f = (0, 1, 2);
        v2 := iota;
        check_2 <= v2.f = (0, 1, 2, 3, 4, 5) and v2.f(sel2) = sel2 - 7;
        y2 <= v2.f(sel2);
    end process;

    p2: s2 <= iota;
    s1 <= iota;
    y1 <= s1.f(sel1);

    check_3 <= s1.f = (0, 1, 2, 3, 4) and s1.f(sel1) = sel1 - 1 and s2.f = (6 => 0);

    p4: process (sel1) is
        constant c1 : rec_t(f(4 to 5)) := iota;
    begin
        check_4 <= c1.f = (0, 1);
    end process;

end architecture;
