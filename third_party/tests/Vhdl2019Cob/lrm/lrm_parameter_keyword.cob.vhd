-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 4.2.1, LCS-2016-049).
-- VHDL-2019: the optional PARAMETER keyword before the formal list of
-- NON-GENERIC subprograms -- a function with a defaulted formal (called
-- positionally, by name and with the default), a procedure with `out` and
-- `inout` formals, and a package function declared and defined with it --
-- beside the regularized `end function f` / `end procedure p` endings.
-- The data comes from `in` ports; each check_<n> port is TRUE for every
-- input.
package lrm_parameter_keyword_pkg is
    function sat parameter (a : integer; lim : natural := 7) return integer;
end package;

package body lrm_parameter_keyword_pkg is
    function sat parameter (a : integer; lim : natural := 7) return integer is
    begin
        if a > lim then return lim;
        elsif a < -lim then return -lim;
        else return a;
        end if;
    end function sat;
end package body;

use work.lrm_parameter_keyword_pkg.all;

entity lrm_parameter_keyword is
    port ( x : in integer range -20 to 20 := 3;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_parameter_keyword is
    function scale parameter (a : integer; b : integer := 2) return integer is
    begin
        return a * b;
    end function scale;

    procedure step parameter (a : in integer; variable o : out integer;
                              variable acc : inout integer) is
    begin
        o := a + 1;
        acc := acc + a;
    end procedure step;
begin
    process (x) is
        variable o, acc : integer;
    begin
        acc := 10;
        step(x, o, acc);
        check_1 <= o = x + 1 and acc = 10 + x;
    end process;

    check_2 <= scale(x) = 2 * x and scale(b => 3, a => x) = 3 * x;
    check_3 <= sat(x) = 7 when x > 7 else
               sat(x) = -7 when x < -7 else
               sat(x) = x and sat(x, 2) = sat(a => x, lim => 2);
end architecture;
