-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/image2.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: 'image and to_string of COMPOSITE values: records (nested
-- too), arrays of integers, an array of records indexed by an enumeration,
-- and arrays of a character enumeration.  The real element of t_nested is
-- dropped.  An `in` port selects one of two values of each object, and
-- each upstream assertion is a check_<n> port comparing the image with the
-- expected string for that value: TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist:
-- 'image of a non-static value, and the implicit to_string of a
-- composite, are not evaluated (read_uhdm defects, not Surelog's).
entity image2 is
    port ( sel : in boolean := true;
           check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of image2 is
    type t_pair is record
        x, y : integer;
    end record;

    type t_nested is record
        p : t_pair;
        b : boolean;
    end record;

    type int_vec is array (natural range <>) of integer;

    type t_enum is (a, b, c);

    type t_pair_vec is array (t_enum) of t_pair;

    type t_abc is ('a', 'b', 'c');
    type t_abc_vec is array (natural range <>) of t_abc;

begin

    p1: process (sel) is
        variable p : t_pair;
        variable n : t_nested;
        variable b : bit_vector(1 to 3);
        variable i : int_vec(1 to 4);
        variable v : t_pair_vec;
        variable a : t_abc_vec(1 to 4);
    begin
        if sel then
            p := (1, 2);
            n := ((42, -5), true);
            b := "101";
            i := (1, 2, -99, 0);
            v := ((1, 2), (3, 4), (5, 6));
            a := "abbc";
        else
            p := (-7, 30);
            n := ((0, 1), false);
            b := "010";
            i := (5, -6, 7, 88);
            v := ((0, 0), (1, -1), (2, 2));
            a := "cbaa";
        end if;
        check_1 <= t_pair'image(p) = "(1,2)" when sel else
                   t_pair'image(p) = "(-7,30)";
        check_2 <= t_nested'image(n) = "((42,-5),true)" when sel else
                   t_nested'image(n) = "((0,1),false)";
        check_3 <= int_vec'image(i) = "(1,2,-99,0)" when sel else
                   int_vec'image(i) = "(5,-6,7,88)";
        check_4 <= (t_pair_vec'image(v) = "((1,2),(3,4),(5,6))"
                    and to_string(v) = "((1,2),(3,4),(5,6))") when sel else
                   (t_pair_vec'image(v) = "((0,0),(1,-1),(2,2))"
                    and to_string(v) = "((0,0),(1,-1),(2,2))");
        check_5 <= (t_abc_vec'image(a) = """abbc""" and to_string(a) = "abbc"
                    and to_string(b) = "101") when sel else
                   (t_abc_vec'image(a) = """cbaa""" and to_string(a) = "cbaa"
                    and to_string(b) = "010");
    end process;

end architecture;
