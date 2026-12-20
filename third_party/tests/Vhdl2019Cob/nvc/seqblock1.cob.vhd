-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/seqblock1.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: the SEQUENTIAL block statement: a `block`
-- inside a process, whose declarative part sees the process variable `a`
-- (c := a + 1) and then hides it with a variable of its own.  The loop
-- bound is an `in` port, and each upstream assertion is a check_<n> port
-- that is TRUE for every input value.
-- EXPECTED TO FAIL: check_1 is not proven on read_uhdm's netlist: the
-- block constant c's initial value reads the block's hiding variable a,
-- not the process variable (uhdm2rtlil #2342).
entity seqblock1 is
    port ( n : in natural range 1 to 100 := 100;
           c_o, a_o : out integer;
           check_1, check_2 : out boolean );
end entity;

architecture test of seqblock1 is
begin

    process (n) is
        variable a : natural;
        variable ok_c, ok_a : boolean;
    begin
        ok_c := true;
        ok_a := true;
        c_o <= 0;
        a_o <= 0;
        for i in 1 to 100 loop
            if i <= n then
                a := i;
                block is
                    constant c : natural := a + 1;
                    variable a : integer := 99;
                begin
                    ok_c := ok_c and c = i + 1;
                    ok_a := ok_a and a = 99;
                    c_o <= c;
                    a_o <= a;
                end block;
            end if;
        end loop;
        check_1 <= ok_c;
        check_2 <= ok_a;
    end process;

end architecture;
