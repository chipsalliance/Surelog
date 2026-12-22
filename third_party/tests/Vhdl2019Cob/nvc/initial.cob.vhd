-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/bounds/initial.vhd (nvc, GPL-3.0-or-later).
-- OBJECTS OF AN UNCONSTRAINED ARRAY TYPE TAKING THEIR BOUNDS FROM THEIR
-- INITIAL VALUE -- a constant, a signal and a process variable declared
-- `integer_vector := (...)` -- and objects constrained by the 'length of
-- those (`integer_vector(1 to c1'length)`), analyzed as VHDL-2019.  The
-- upstream checked that a six-element initial value is rejected for a
-- five-element object; here the initial values fit, the reals are
-- integers, one element of each comes from an `in` port, and each
-- check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: the
-- process variable v1, whose elements other than v1(4) are never written,
-- loses its initial value for those elements (uhdm2rtlil #2361; it aborted
-- on #2267, then failed on #2328, before).
entity initial is
    port ( a : in integer range -100 to 100 := 0;
           s_o : out integer;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of initial is
    constant c1 : integer_vector := (1, 0, 1, 0, 1);
    constant c2 : integer_vector(1 to c1'length) := (0, 1, 0, 1, c1(2));
    signal s1 : integer_vector := (1, 0, 1, 0, 1);
    signal s2 : integer_vector(1 to s1'length) := (0, 1, 0, 1, 1);
begin
    s1(2) <= a;
    s2 <= (others => a);

    p1: process (a, s1) is
        variable v1 : integer_vector := (1, 0, 1, 0, 1);
        variable v2 : integer_vector(1 to v1'length) := (0, 1, 0, 1, 1, others => 2);
        variable sum : integer;
    begin
        v1(4) := a;
        sum := 0;
        for i in v1'range loop
            sum := sum + v1(i);
        end loop;
        s_o <= sum;
        check_3 <= v1'left = 0 and v1'right = 4 and v1'ascending and v2'left = 1
                   and v2'length = 5 and sum = 2 + a;
        check_4 <= s1(0) = 1 and s1(2) = a and s1(4) = 1 and s1'length = 5;
    end process;

    check_1 <= c1'left = 0 and c1'right = 4 and c1'ascending and c2'right = 5
               and c2(5) = 1 and c2(1) = 0;
    check_2 <= s2'left = 1 and s2'right = 5 and s2(3) = a;
end architecture;
