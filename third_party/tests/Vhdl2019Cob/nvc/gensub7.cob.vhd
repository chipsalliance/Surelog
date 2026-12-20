-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/gensub7.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a generic function whose local variable is declared with
-- the 'subtype of a value generic (`variable rv : init'subtype := init`)
-- and whose generic operator `"+" (l : t; r : integer) return t is <>`
-- binds to numeric_std's and numeric_bit's unsigned + natural, and to
-- integer's "+".  Instantiated three times under one name.  The upstream
-- function had no parameters and summed from the generic `init`; here a
-- second, parameterised generic function adds 3 to an `in` port value
-- the same way.  Each upstream assertion is a check_<n> port, TRUE for
-- every input.
-- EXPECTED TO FAIL: check_1 and check_2 are not proven on read_uhdm's
-- netlist: the unconstrained value generic `init` of each instance gets
-- no width (uhdm2rtlil #2339, a reader defect, not Surelog's).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use ieee.numeric_bit.all;

entity gensub7 is
    port ( a : in ieee.numeric_std.unsigned(3 downto 0) := "0000";
           i : in integer range -1000 to 1000 := 0;
           s_o : out ieee.numeric_std.unsigned(3 downto 0);
           check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of gensub7 is

    function generic_sum
        generic (
            type t;
            init : t;
            function "+" (l : t; r : integer) return t is <>)
        return t
    is
        variable rv : init'subtype := init;
    begin
        for i in 1 to 3 loop
            rv := rv + 1;
        end loop;
        return rv;
    end function;

    function generic_add3
        generic (
            type t;
            function "+" (l : t; r : integer) return t is <>)
        parameter (x : t)
        return t
    is
        variable rv : x'subtype := x;
    begin
        for i in 1 to 3 loop
            rv := rv + 1;
        end loop;
        return rv;
    end function;

    function sum is new generic_sum generic map (
        t => ieee.numeric_std.unsigned,
        init => ieee.numeric_std.to_unsigned(0, 4));
    function sum is new generic_sum generic map (
        t => ieee.numeric_bit.unsigned,
        init => ieee.numeric_bit.to_unsigned(0, 4));
    function sum is new generic_sum generic map (
        t => integer,
        init => 0);

    function add3 is new generic_add3 generic map (t => ieee.numeric_std.unsigned);
    function add3 is new generic_add3 generic map (t => integer);

begin
    p1: process (a, i) is
        variable us : ieee.numeric_std.unsigned(3 downto 0);
        variable ub : ieee.numeric_bit.unsigned(3 downto 0);
        variable iv : integer;
    begin
        us := sum;
        ub := sum;
        iv := sum;
        check_1 <= us = ieee.numeric_std.to_unsigned(3, 4);
        check_2 <= ub = ieee.numeric_bit.to_unsigned(3, 4);
        check_3 <= iv = 3;
        check_4 <= add3(a) = a + 3;
        check_5 <= add3(i) = i + 3;
        s_o <= add3(a);
    end process;
end architecture;
