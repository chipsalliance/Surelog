-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/parse/issue760.vhd (nvc, GPL-3.0-or-later).
-- An explicit subprogram in a PACKAGE BODY that HIDES an IMPLICIT one
-- declared with the array type in the package header: the upstream body
-- declared its own to_string(t_array); here (strings are not
-- synthesizable) the body declares its own minimum(t_array), which
-- returns the leftmost element instead of the smallest.  A function of
-- the body calls minimum and gets the body's; outside the package the
-- predefined minimum is still the one visible.  The values come from
-- `in` ports, and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: x'left
-- of an unconstrained formal whose actual is an aggregate is not evaluated
-- (uhdm2rtlil #2196).
package issue760_pkg is
    type t_array is array (natural range <>) of integer;
    function leftmost (x : t_array) return integer;
end package;

package body issue760_pkg is
    -- Hides the predefined minimum declared in the package header.
    function minimum (x : t_array) return integer is
    begin
        return x(x'left);
    end function;

    function leftmost (x : t_array) return integer is
    begin
        return minimum(x);
    end function;
end package body;

use work.issue760_pkg.all;

entity issue760 is
    port ( a, b, c : in integer range -100 to 100 := 0;
           m_o : out integer;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of issue760 is
    signal v : t_array(0 to 2);
    signal m, l : integer;
begin
    v <= (a, b, c);
    m <= minimum(v);
    l <= leftmost(v);
    m_o <= m;
    check_1 <= l = a;
    check_2 <= m <= a and m <= b and m <= c and (m = a or m = b or m = c);
    check_3 <= leftmost(t_array'(c, a)) = c;
end architecture;
