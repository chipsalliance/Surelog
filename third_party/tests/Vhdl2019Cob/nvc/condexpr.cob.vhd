-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/simp/condexpr.vhd and test/simp/condvar.vhd (nvc,
-- GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-006): CONDITIONAL RETURN statements -- `return 2
-- when x > 1 else unaffected;` in a function, `return when x = 2;` in a
-- procedure -- a conditional expression as a constant's initial value, and
-- a conditional variable assignment ending in `else unaffected`.  The
-- tested value comes from an `in` port, and each check_<n> port is TRUE
-- for every input.
-- EXPECTED TO FAIL: check_2 is not proven: `return 2 when x > 1 else
-- unaffected` becomes a two-operand conditional operation (Surelog #4674);
-- check_3 is not proven on read_uhdm's netlist: the procedure's second
-- conditional return is not taken (uhdm2rtlil #2220).
entity condexpr is
  port ( x : in integer range -10 to 10 := 0;
         y_o : out integer;
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of condexpr is
    constant c1 : integer := 1 when 1 > 2 else 5;

    function foo (x : integer) return integer is
    begin
        return 2 when x > 1 else unaffected;
        return 5 when x < 0 else 7;
    end function;

    procedure bar (x : integer; variable r : out integer) is
    begin
        r := 1;
        return when x = 2;
        r := 2;
        return when x > 0;
        r := 3;
    end procedure;
begin

    process (x) is
        variable r, v : integer;
    begin
        bar(x, r);
        v := 9;
        v := 1 when x > 2 else unaffected;
        y_o <= foo(x);
        check_1 <= c1 = 5;
        if x > 1 then
            check_2 <= foo(x) = 2;
        elsif x < 0 then
            check_2 <= foo(x) = 5;
        else
            check_2 <= foo(x) = 7;
        end if;
        if x = 2 then
            check_3 <= r = 1;
        elsif x > 0 then
            check_3 <= r = 2;
        else
            check_3 <= r = 3;
        end if;
        check_4 <= (v = 1) = (x > 2) and (v = 9) = (x <= 2);
    end process;

end architecture;
