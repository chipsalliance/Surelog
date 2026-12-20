-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/conv9.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: type conversion between closely related RECORD types, whose
-- elements match by NAME, not position (t_rec2(r1) swaps x and y), nested
-- records and an unconstrained array element included.  The real element
-- z of t_rec4 is an integer here.  The values converted come from `in`
-- ports, and each upstream assertion is a check_<n> port, TRUE for every
-- input (the upstream literal values are the default inputs).
-- EXPECTED TO FAIL: check_2 to check_4 are not proven on read_uhdm's
-- netlist: the nested record element x is converted by position, not by
-- name, and a conversion to t_rec4, whose element y is unconstrained, is
-- wrong (uhdm2rtlil #2357, after #2189).
entity conv9 is
    port ( a  : in integer range -1000 to 1000 := 1;
           b  : in integer range -1000 to 1000 := 2;
           c  : in integer range -1000 to 1000 := 9;
           x_o, y_o : out integer;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of conv9 is
    type t_rec1 is record
        x, y : integer;
    end record;

    type t_rec2 is record
        y, x : integer;
    end record;

    type t_rec3 is record
        x : t_rec1;
        y : integer_vector(1 to 3);
        z : integer;
    end record;

    type t_rec4 is record
        y : integer_vector;
        x : t_rec2;
        z : integer;
    end record;

begin

    p1: process (a, b, c) is
        variable r1 : t_rec1;
        variable r2 : t_rec2;
        variable r3 : t_rec3;
        variable r4 : t_rec4(y(1 to 3));
    begin
        r1 := (a, b);
        r2 := t_rec2(r1);
        check_1 <= r2 = (b, a);
        x_o <= r2.x;
        y_o <= r2.y;
        r3 := (x => (a, b), y => (c, a, b), z => c);
        r4 := t_rec4(r3);
        check_2 <= r4.x = (b, a) and r4.y = (c, a, b) and r4.z = c;
        r4 := ((b, c, a), (c, b), a);
        r3 := t_rec3(r4);
        check_3 <= r3.x = (b, c) and r3.y = (b, c, a) and r3.z = a;
        -- the upstream values
        r4 := ((7, 8, 9), (6, 5), 1);
        r3 := t_rec3(r4);
        check_4 <= r3.x = (5, 6) and r3.y = (7, 8, 9) and r3.z = 1;
    end process;

end architecture;
