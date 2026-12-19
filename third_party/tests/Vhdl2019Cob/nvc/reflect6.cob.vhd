-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/reflect6.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: 'reflect of array TYPES (std.reflection subtype mirrors):
-- class, dimensions, bounds, direction and length of arrays indexed by a
-- user integer type, by a range of it and by integer.  A new `in` port
-- indexes one array of each type and is passed through; each upstream
-- assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_4 is not proven on read_uhdm's netlist: the
-- element select c(k) by the signed index k into the -1 to 1 array misses
-- the negative index (uhdm2rtlil #2283).
use std.reflection.all ;

entity reflect6 is
    port ( k : in integer range -1 to 1 := 0;
           bits : in bit_vector(2 downto 0) := "000";
           y : out bit;
           check_1, check_2, check_3, check_4 : out boolean ) ;
end entity ;

architecture arch of reflect6 is

    type myint_t is range -5 to 5 ;

    type a_t is array(myint_t range -1 to 1) of bit ;
    type b_t is array(myint_t) of bit ;
    type c_t is array(-1 to 1) of bit ;

    signal c : c_t ;

begin

    c <= (bits(2), bits(1), bits(0)) ;
    y <= c(k) ;
    check_4 <= c(k) = bits(1 - k) ;

    tb : process (k)
        variable stm  : subtype_mirror ;
        variable astm : array_subtype_mirror ;
    begin

        stm := a_t'reflect ;
        astm := stm.to_array ;
        check_1 <= stm.get_type_class = CLASS_ARRAY
                   and astm.dimensions = 1
                   and astm.left = index(-1)
                   and astm.right = index(1)
                   and astm.ascending
                   and astm.length = index(3) ;

        stm := b_t'reflect ;
        check_2 <= stm.get_type_class = CLASS_ARRAY ;

        stm := c_t'reflect ;
        astm := stm.to_array ;
        check_3 <= stm.get_type_class = CLASS_ARRAY
                   and astm.dimensions = 1
                   and astm.left = index(-1)
                   and astm.right = index(1)
                   and astm.ascending
                   and astm.length = index(3) ;

    end process ;

end architecture ;
