-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/attr18.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: TYPE attributes applied to OBJECTS (x'image, x'leftof(..),
-- y'length on a variable of an enumeration type) beside t_abc'length and
-- t_small'length.  The variables take their values from `in` ports, and
-- each upstream assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_1 and check_2 are not proven on read_uhdm's
-- netlist: 'image of a non-static value is not evaluated, and
-- x'leftof(n) of a narrow integer-range port is widened without its sign
-- (read_uhdm defects, not Surelog's).
entity attr18 is
    port ( xi : in integer range -1000 to 1000 := 42;
           n  : in integer range -1000 to 1000 := 5;
           yi : in natural range 0 to 2 := 0;
           y_o : out natural;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of attr18 is
begin

    process (xi, n, yi) is
        type t_abc is (a, b, c);
        type t_small is range 1 to 10;
        variable x : integer;
        variable y : t_abc;
    begin
        x := xi;
        y := t_abc'val(yi);
        y_o <= t_abc'pos(y);
        check_1 <= x'image = integer'image(xi)
                   and (x'image = "42" or xi /= 42);
        check_2 <= x'leftof(n) + 1 = n;
        check_3 <= t_abc'length = 3 and y'length = 3 and t_small'length = 10;
    end process;

end architecture;
