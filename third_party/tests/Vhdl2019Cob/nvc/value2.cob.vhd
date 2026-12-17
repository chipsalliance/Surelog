-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/value2.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: 'value of COMPOSITE types -- records (nested too), arrays of
-- integers, an array of records and arrays of a character enumeration,
-- with free spacing in the string.  The real element of t_nested is
-- dropped.  An `in` port selects one of two strings for each type, and
-- each upstream assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_5 is not proven on read_uhdm's netlist:
-- T'value of an array of a character enumeration is not folded (#4660).
entity value2 is
    port ( sel : in boolean := true;
           check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of value2 is
    type t_pair is record
        x, y : integer;
    end record;

    type t_int_vec is array (natural range <>) of integer;

    type t_nested is record
        p : t_pair;
        b : boolean;
        i : t_int_vec(1 to 2);
    end record;

    type t_pair_pair is array (1 to 2) of t_pair;

    type t_abc is ('a', 'b', 'c');
    type t_abc_vec is array (natural range <>) of t_abc;
begin

    check_1 <= (t_pair'value("(1,2)") = (1, 2) and t_pair'value("( 4, 6   )") = (4, 6))
               when sel else t_pair'value("(-3, 8)") = (-3, 8);
    check_2 <= t_nested'value("((1, 2), true, (5, 6))") = ((1, 2), true, (5, 6))
               when sel else t_nested'value("((0,0),false,(7,-7))") = ((0, 0), false, (7, -7));
    check_3 <= t_int_vec'value("(1,2,3)") = (1, 2, 3)
               when sel else t_int_vec'value("( 9 )") = (0 => 9);
    check_4 <= t_pair_pair'value("((1,2), (3,  4))") = ((1,2), (3,4))
               when sel else t_pair_pair'value("((0,1),(1,0))") = ((0,1), (1,0));
    check_5 <= (t_abc_vec'value("abc") = "abc" and t_abc_vec'value(" bbc  ") = "bbc")
               when sel else t_abc_vec'value("cab") = "cab";

end architecture;
