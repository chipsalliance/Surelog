-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/real5.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: the predefined ORDERING operators of a one-dimensional
-- array of a scalar type (lexicographic: <, <=, >, >= between arrays of
-- different lengths, a prefix ordering before the longer array) and the
-- predefined MAXIMUM / MINIMUM of such an array.  The upstream array was
-- of real; here it is an integer_vector built from `in` ports (a real is
-- not synthesizable), and each upstream assertion is a check_<n> port
-- that is TRUE for every input value.  The upstream values are kept as
-- one more check.
-- EXPECTED TO FAIL: check_1, check_3, check_5, check_6 and check_7 are
-- not proven on read_uhdm's netlist: the array ordering operators compare
-- the packed bits, not element by element (uhdm2rtlil #2208), and
-- maximum / minimum of an array are unbound (uhdm2rtlil #2209).
entity real5 is
    port ( a, b, c : in integer range -100 to 100 := 0;
           mx, mn : out integer;
           check_1, check_2, check_3, check_4, check_5, check_6,
           check_7 : out boolean );
end entity;

architecture test of real5 is
    signal v : integer_vector(1 to 3);
    signal max_s, min_s : integer;
begin

    v <= (a, b, c);

    -- the largest and smallest of a, b, c, without the predefined functions
    max_s <= a when a >= b and a >= c else b when b >= c else c;
    min_s <= a when a <= b and a <= c else b when b <= c else c;

    mx <= maximum(v);
    mn <= minimum(v);

    check_1 <= v < (a + 1, b, c);
    check_2 <= v <= v;
    check_3 <= v > (0 => a - 1);
    check_4 <= v >= v;
    check_5 <= maximum(v) = max_s and minimum(v) = min_s;
    -- a prefix orders before the longer array
    check_6 <= integer_vector'(a, b) < v and not (v <= integer_vector'(a, b));
    -- the upstream values: (1, 2, 3) < (2, 3, 4), maximum 3, minimum 1
    check_7 <= (v < (2, 3, 4) and maximum(v) = 3 and minimum(v) = 1)
               when a = 1 and b = 2 and c = 3 else true;

end architecture;
