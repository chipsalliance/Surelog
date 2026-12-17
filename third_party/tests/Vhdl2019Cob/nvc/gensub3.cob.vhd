-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/gensub3.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a GENERIC SUBPROGRAM declared in a package (with a body in
-- the package body) and instantiated in a SECOND package, twice under
-- one overloaded name (integer and numeric_std unsigned instead of the
-- upstream real); the design uses the instances through `use
-- work.pack2.all`.  The stimulus is an `in` port; each upstream
-- assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_1 and check_2 are not proven on read_uhdm's
-- netlist: a call of a generic subprogram instance with constant
-- arguments reads its value generic n as 0 (uhdm2rtlil #2198, a reader
-- defect, not Surelog's).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package pack1 is
    function adder generic (type t;
                            function "+"(l, r : t) return t is <>;
                            n : t) (x : t) return t;
end package;

package body pack1 is
    function adder generic (type t;
                            function "+"(l, r : t) return t is <>;
                            n : t) (x : t) return t is
    begin
        return x + n;
    end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.pack1.all;

package pack2 is
    function add1 is new adder generic map (t => integer, n => 1);
    function add1 is new adder generic map (t => unsigned, n => to_unsigned(1, 8));
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity gensub3 is
    port ( s : in integer range -1000 to 1000 := 0;
           u : in unsigned(7 downto 0) := (others => '0');
           a_o : out integer;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

use work.pack2.all;

architecture test of gensub3 is
begin
    a_o <= add1(s);
    check_1 <= add1(1) = 2;
    check_2 <= add1(to_unsigned(2, 8)) = 3;
    check_3 <= add1(s) = s + 1;
    check_4 <= add1(u) = u + 1;
end architecture;
