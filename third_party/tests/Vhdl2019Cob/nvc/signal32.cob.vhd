-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/signal32.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: INFERRED CONSTRAINTS (LCS-2016-019): a signal or variable of
-- an unconstrained type -- integer_vector, and a record whose element is
-- integer_vector -- takes its constraint from its initial value.  The
-- element the test wrote is driven from an `in` port, and each upstream
-- assertion is a check_<n> port that is TRUE for every input value.
-- EXPECTED TO FAIL: check_2 to check_4 are not proven on read_uhdm's
-- netlist: get_rec's aggregate for the unconstrained integer_vector
-- element is packed at 32 bits per integer (uhdm2rtlil #2343).
entity signal32 is
    port ( d : in integer range 0 to 1023 := 5;
           x1 : in integer range 0 to 1023 := 9;
           s1_o : out integer_vector(0 to 2);
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of signal32 is
    type rec_t is record
        x : integer_vector;
    end record;

    function get_rec return rec_t is
    begin
        return (x => (5, 6));
    end function;

    signal s1 : integer_vector := (1, 2, 3);
    signal s2 : rec_t := get_rec;
begin

    s1(0 to 1) <= (1, 2);
    s1(2) <= d;
    s2 <= get_rec;
    s1_o <= s1;

    check_1 <= s1'length = 3 and s1'left = 0 and s1(1) = 2 and
               s1 = (1, 2, d);
    check_2 <= s2.x'length = 2 and s2.x = (5, 6);

    p1: process (x1) is
        variable v1 : integer_vector := (1, 2, 3);
        variable v2 : rec_t := get_rec;
    begin
        v2 := get_rec;
        check_3 <= v1'length = 3 and v1(2) = 3 and
                   v2.x'length = 2 and v2.x = (5, 6);
        v2.x(1) := x1;
        check_4 <= v2.x = (5, x1);
    end process;

end architecture;
