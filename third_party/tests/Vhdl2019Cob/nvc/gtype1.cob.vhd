-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/bounds/gtype1.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-059): a generic package whose generic type is an
-- ARRAY with an unspecified index and element type --
-- `type A is array (type is range <>) of type is private` -- and whose
-- box-defaulted generic functions are typed by A'element and A'index; the
-- package body builds arrays from A'index'low (an aggregate, a null array
-- through a conditional return, and a recursion through the generic "&").
-- Instantiated for two array types; the element value comes from an `in`
-- port, and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_2 and check_3 are not proven on read_uhdm's
-- netlist: with a run-time actual, create_recurse's `init &
-- create_recurse(...)` in a conditional return loses its right operand, and
-- create_rt(1, b)'length, of a call returning a conditional expression, is
-- not evaluated (uhdm2rtlil #2333, after #2279 and #2280).
package test_pkg is
  generic (
    type A is array (type is range <>) of type is private ;
    function "&" (L : A'element ; R : A) return A is <> ;
    function "+" (L : A'index ; R : integer) return A'index is <>
   ) ;

    function create_rt (size : natural ; init : A'element) return A ;

    function create_recurse (size : natural ; init : A'element) return A ;

    function next_index (i : A'index) return A'index ;

end package ;

package body test_pkg is

    constant NULL_LOW : A'index := A'index'low when A'index'high - A'index'low > 0 else A'index'high ;
    constant NULL_HIGH : A'index := A'index'high when A'index'high - A'index'low > 0 else A'index'low ;
    subtype NULL_RANGE is A'index range NULL_HIGH to NULL_LOW ;

    function create_rt (size : natural ; init : A'element) return A is
        constant rv : A(A'index'low to A'index'low + size - 1) := (others => init) ;
        variable nullarray : A(NULL_RANGE) ;
    begin
        return nullarray when size = 0 else rv ;
    end function ;

    function create_recurse (size : natural ; init : A'element) return A is
        variable nullarray : A(NULL_RANGE) ;
    begin
        return nullarray when size = 0 else
               A'(A'index'low => init) when size = 1 else
               init & create_recurse(size - 1, init) ;
    end function ;

    function next_index (i : A'index) return A'index is
    begin
        return i + integer'(1) ;
    end function ;

end package body ;

entity gtype1 is
  port ( a : in integer range -1000 to 1000 := 0 ;
         b : in bit_vector(1 downto 0) := "00" ;
         check_1, check_2, check_3, check_4 : out boolean ) ;
end entity ;

architecture arch of gtype1 is

    subtype myint is integer range 25 to 40 ;
    type myarray is array (myint range <>) of integer ;

    type bvarray is array (natural range <>) of bit_vector(1 downto 0) ;

    package mytest_pkg is new work.test_pkg generic map (A => myarray) ;
    package bvtest_pkg is new work.test_pkg generic map (A => bvarray) ;

begin

    process (a, b) is
        variable v3 : myarray(25 to 27) ;
        variable v2 : myarray(25 to 26) ;
        variable w3 : bvarray(0 to 2) ;
    begin
        v3 := mytest_pkg.create_rt(3, a) ;
        v2 := mytest_pkg.create_recurse(2, a) ;
        w3 := bvtest_pkg.create_recurse(3, b) ;
        check_1 <= v3 = (a, a, a) ;
        check_2 <= v2 = (a, a) ;
        check_3 <= w3 = (b, b, b) and bvtest_pkg.create_rt(1, b)'length = 1 ;
        check_4 <= mytest_pkg.next_index(25) = 26
                   and mytest_pkg.create_rt(0, a)'length = 0 ;
    end process ;

end architecture ;
