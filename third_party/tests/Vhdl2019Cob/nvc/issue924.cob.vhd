-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue924.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a GENERIC PACKAGE with a type generic, a value generic of
-- that type and a generic function defaulted by box (`function
-- to_string(x : A) return string is <>`), instantiated with A =>
-- numeric_std signed, so the box binds to numeric_std's to_string.  The
-- package declares a constant of the generic type and a function that
-- concatenates two images.  The operands are `in` ports; each upstream
-- assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: read_uhdm refusal (uhdm2rtlil #2190): the implicit
-- to_string of a numeric_std signed value known only at run time is
-- simulation-only state, and the check ports read it.
package testpkg is
    generic (
        type A;
        val : A;
        function to_string(x : A) return string is <> );

    constant x : A := val;

    function doit(l, r : A) return string;
end package;

package body testpkg is
    function doit(l, r : A) return string is
    begin
        return to_string(l) & to_string(r);
    end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity issue924 is
    port ( l, r : in signed(15 downto 0) := (others => '0');
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture arch of issue924 is
    package test_signed is new work.testpkg
        generic map (A => signed, val => to_signed(12, 16));
    constant img : string(1 to 32) := test_signed.doit(l'subtype'(to_signed(44, 16)), to_signed(55, 16));
    signal s : string(1 to 32);
begin
    s <= test_signed.doit(l, r);
    check_1 <= test_signed.doit(to_signed(44, 16), to_signed(55, 16))
               = "00000000001011000000000000110111";
    check_2 <= test_signed.x = 12;
    -- the image of l is the first 16 characters, MSB first
    check_3 <= (s(1) = '1') = (l(15) = '1') and (s(16) = '1') = (l(0) = '1')
               and (s(17) = '1') = (r(15) = '1') and (s(32) = '1') = (r(0) = '1');
    check_4 <= img(11) = '1' and img(12) = '0';
end architecture;
