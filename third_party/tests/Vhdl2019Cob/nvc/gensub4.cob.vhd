-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/gensub4.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a RECURSIVE generic subprogram (factorial) declared in a
-- package with three generic operators defaulted by box (`is <>`) and a
-- value generic `one`; the recursion calls the generic function itself.
-- It is instantiated as `function fact_int is new work.genfact.fact`.
-- The upstream real instance is replaced by numeric_std unsigned; the
-- recursion depends on the argument's value, so (as in any synthesis)
-- it is only ever called with a constant: the `in` port selects one of
-- the six constant calls through a for loop.
-- Each upstream assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist: the
-- constant calls read the value generic `one` as 0, so the recursion
-- never ends (uhdm2rtlil #2198, a reader defect, not Surelog's).
library ieee;
use ieee.numeric_std.all;

package genfact is
    function fact generic (type t;
                           function "*"(l, r : t) return t is <>;
                           function "-"(l, r : t) return t is <>;
                           function "<"(l, r : t) return boolean is <>;
                           one : t) (n : t) return t;
end package;

package body genfact is
    function fact generic (type t;
                           function "*"(l, r : t) return t is <>;
                           function "-"(l, r : t) return t is <>;
                           function "<"(l, r : t) return boolean is <>;
                           one : t) (n : t) return t is
    begin
        if n < one then
            return one;
        else
            return n * fact(n - one);
        end if;
    end function;
end package body;

entity gensub4 is
    port ( s : in natural range 0 to 5 := 0;
           f_o : out integer;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of gensub4 is
    function fact_int is new work.genfact.fact
        generic map (t => integer, one => 1);
    type table_t is array (0 to 5) of integer;
    constant table : table_t := (1, 1, 2, 6, 24, 120);
    signal f : integer;
begin
    process (s) is
        variable r : integer;
    begin
        r := 0;
        for k in 0 to 5 loop
            if s = k then
                r := fact_int(k);
            end if;
        end loop;
        f <= r;
    end process;
    f_o <= f;
    check_1 <= fact_int(1) = 1;
    check_2 <= fact_int(5) = 120;
    check_3 <= f = table(s);
end architecture;
