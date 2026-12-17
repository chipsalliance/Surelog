-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/integer2.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: INTEGER is 64 bits.  Its bounds (integer'left =
-- -9223372036854775808), an array indexed near integer'left whose 'length
-- is taken directly and through a function, and an unconstrained
-- constant whose index range starts at integer'left.  The values that
-- went through variables come from `in` ports, and each upstream
-- assertion is a check_<n> port, TRUE for every input.  The overflow of
-- integer'high + 1 and the textual 'image / 'value checks are dropped.
-- EXPECTED TO FAIL: check_2 and check_3 are not proven on read_uhdm's
-- netlist: 'length of an unconstrained formal is not evaluated, and an
-- element at an index near integer'left is not found (read_uhdm defects,
-- not Surelog's).
entity integer2 is
    port ( x, y : in integer range -1000000000000 to 1000000000000 := 1;
           s_o : out integer;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of integer2 is
    type array_t is array (integer range <>) of integer;

    function get_length (a : array_t) return integer is
    begin
        return a'length;
    end function;

    function get_array return array_t is
    begin
        return (1, 2, 3);
    end function;

    signal s : integer := 0;
begin

    s <= x + y;
    s_o <= s;

    check_1 <= integer'left = -9223372036854775807 - 1
               and integer'right = 9223372036854775807
               and s - y = x;

    p2: process (x) is
        variable a : array_t(-9223372036854775807 to -9223372036854775800);
        constant c : array_t := get_array;
    begin
        a(-9223372036854775807) := x;
        check_2 <= a'length = 8 and get_length(a) = 8 and c'length = 3
                   and a(-9223372036854775807) = x;
        check_3 <= c'left = integer'left and c'right = integer'left + 2
                   and c(-9223372036854775807) = 2;
    end process;

end architecture;
