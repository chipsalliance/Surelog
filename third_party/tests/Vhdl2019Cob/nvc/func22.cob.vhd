-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/func22.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a function that knows its return vector size
-- (`function iota return result_t of integer_vector`): the size of
-- result_t is taken from the target of each call (signal, variable or
-- constant, of several index ranges).  An `in` port selects an element of
-- each result, and the upstream assertions are check_<n> ports, TRUE for
-- every input.
-- EXPECTED TO FAIL: check_1 to check_4 are not proven on read_uhdm's
-- netlist: iota, specialised to a constrained ascending result_t and
-- evaluated at compile time, returns its elements reversed (uhdm2rtlil
-- #2277), and the constant c1 compared with an aggregate is false
-- (uhdm2rtlil #2275).
entity func22 is
    port ( sel1 : in integer range 1 to 5 := 1;
           sel2 : in integer range 7 to 12 := 7;
           y1, y2 : out integer;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of func22 is

    function iota return result_t of integer_vector is
        variable result : result_t;
        variable counter : natural;
    begin
        for i in result'range loop
            result(i) := counter;
            counter := counter + 1;
        end loop;
        return result;
    end function;

    signal s1 : integer_vector(1 to 5);
    signal s2 : integer_vector(6 to 6);

begin

    p1: process (sel2) is
        variable v1 : integer_vector(1 to 3);
        variable v2 : integer_vector(7 to 12);
    begin
        v1 := iota;
        check_1 <= v1 = (0, 1, 2);
        v2 := iota;
        check_2 <= v2 = (0, 1, 2, 3, 4, 5) and v2(sel2) = sel2 - 7;
        y2 <= v2(sel2);
    end process;

    p2: s2 <= iota;
    s1 <= iota;
    y1 <= s1(sel1);

    check_3 <= s1 = (0, 1, 2, 3, 4) and s1(sel1) = sel1 - 1 and s2 = (6 => 0);

    p4: process (sel1) is
        constant c1 : integer_vector(4 to 5) := iota;
    begin
        check_4 <= c1 = (0, 1);
    end process;

end architecture;
