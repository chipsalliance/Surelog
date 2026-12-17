-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/cond5.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: CONDITIONAL EXPRESSIONS (`a when c else b`) as the values of
-- constant declarations, of integer, bit_vector and record type, the
-- conditions on 'path_name.  New: the same form as the value of a
-- record signal, selected by an `in` port.  Each
-- upstream assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: a
-- record aggregate zero-extends the signed integer port v (a read_uhdm
-- defect, not Surelog's).
entity cond5 is
    port ( sel : in natural range 0 to 3 := 0;
           v   : in integer range -100 to 100 := 0;
           r_o : out integer;
           check_1, check_3 : out boolean );
end entity;

architecture test of cond5 is
    type rec is record
        x, y : integer;
    end record;

    constant c0 : integer := 10 when cond5'path_name = ":cond5:" else 5;
    constant c1 : bit_vector(1 to 3) := "101" when cond5'path_name = ":cond5:" else "111";
    constant c2 : rec := (1, 2) when cond5'path_name = ":cond5:xxxx"
                         else (5, 6) when cond5'path_name = ":cond5:yyy" else (7, 8);
    signal r : rec := (0, 0);
begin

    r <= (v, 0) when sel = 0 else
         (0, v) when sel = 1 else
         (v, v) when sel = 2 else c2;
    r_o <= r.x + r.y;

    -- the upstream values when cond5 is the top; under a testbench the
    -- path name differs and so do c0 and c1
    check_1 <= c0 = 10 and c1 = "101" and c2 = (7, 8)
                   when cond5'path_name = ":cond5:" else
               c0 = 5 and c1 = "111" and c2 = (7, 8);
    check_3 <= r.x + r.y = v when sel < 2 else
               r.x + r.y = 2 * v when sel = 2 else
               r = (7, 8);

end architecture;
