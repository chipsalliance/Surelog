-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 4.2.1, 6.5.5, 6.5.6.2, LCS-2016-049).
-- VHDL-2019: a generic FUNCTION whose generic list holds an INTERFACE
-- PACKAGE (`package p is new lrm_genpkg_subprog_gp generic map (<>)`) and
-- whose formals follow the `parameter` keyword; the function reads the
-- package's generic constant and calls the package's function.  It is
-- instantiated twice, once per instance of the generic package, and the
-- second package instance is mapped with a generic map whose actual is
-- the first instance's constant.  The data comes from `in` ports; each
-- check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_4 is not proven on read_uhdm's netlist: the
-- compile-time calls apply3(11, 4) and apply7(0, 1) lose the interface
-- package's function and constant (uhdm2rtlil #2395).
package lrm_genpkg_subprog_gp is
    generic ( N : natural; OFS : integer := 0 );
    constant TWICE : natural := 2 * N;
    function scale (x : natural) return integer;
end package;

package body lrm_genpkg_subprog_gp is
    function scale (x : natural) return integer is
    begin
        return x * N + OFS;
    end function;
end package body;

package lrm_genpkg_subprog_p3 is new work.lrm_genpkg_subprog_gp
    generic map (N => 3);
package lrm_genpkg_subprog_p7 is new work.lrm_genpkg_subprog_gp
    generic map (N => work.lrm_genpkg_subprog_p3.TWICE + 1, OFS => -5);

entity lrm_genpkg_subprog is
    port ( a : in natural range 0 to 1000 := 11;
           b : in natural range 0 to 1000 := 4;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_genpkg_subprog is
    function apply
        generic ( package p is new work.lrm_genpkg_subprog_gp generic map (<>) )
        parameter ( x, y : natural ) return integer is
    begin
        return p.scale(x) + y * p.TWICE;
    end function;

    function apply3 is new apply generic map (p => work.lrm_genpkg_subprog_p3);
    function apply7 is new apply generic map (p => work.lrm_genpkg_subprog_p7);
begin
    check_1 <= apply3(a, b) = 3 * a + 6 * b;
    check_2 <= apply7(a, b) = 7 * a - 5 + 14 * b;
    check_3 <= apply3(x => b, y => a) - apply7(b, 0) = 6 * a - 4 * b + 5;
    check_4 <= apply3(11, 4) = 57 and apply7(0, 1) = 9;
end architecture;
