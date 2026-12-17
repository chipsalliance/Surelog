-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/gensub2.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a GENERIC SUBPROGRAM declared in an architecture, with a
-- type generic, a generic operator with a box default (`function "+"
-- (l, r : t) return t is <>`) and a value generic, instantiated twice
-- under ONE overloaded name for two types (integer and numeric_std
-- unsigned instead of the upstream real).  The stimulus is an `in`
-- port; each upstream assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_1 and check_2 are not proven on read_uhdm's
-- netlist: a call of a generic subprogram instance with constant
-- arguments reads its value generic n as 0 (uhdm2rtlil #2198, a reader
-- defect, not Surelog's).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity gensub2 is
    port ( s : in integer range -1000 to 1000 := 0;
           u : in unsigned(7 downto 0) := (others => '0');
           a_o : out integer;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of gensub2 is
    function adder generic (type t;
                            function "+"(l, r : t) return t is <>;
                            n : t) (x : t) return t is
    begin
        return x + n;
    end function;

    function add1 is new adder generic map (t => integer, n => 1);
    function add1 is new adder generic map (t => unsigned, n => to_unsigned(1, 8));
begin
    a_o <= add1(s);
    check_1 <= add1(1) = 2;
    check_2 <= add1(to_unsigned(2, 8)) = 3;
    check_3 <= add1(s) = s + 1;
    check_4 <= add1(u) = u + 1;
end architecture;
