-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/cover16.vhd (nvc, GPL-3.0-or-later).
-- Logical operators mixing a std_logic_vector and a std_logic scalar
-- (b and d, d and b, '1' and b) and the unary reduction `and d`.  The
-- upstream process applied them one per nanosecond to constants; here
-- every form is evaluated on `in` ports, and check_<n> ports compare
-- each with its bitwise definition: TRUE for every input.
-- EXPECTED TO FAIL: check_1 is not proven on read_uhdm's netlist: the
-- scalar of `b and d` is zero-extended instead of applied to every
-- element (a read_uhdm defect, not Surelog's).
library ieee;
use ieee.std_logic_1164.all;

entity cover16 is
    port ( b : in std_logic := '0';
           d : in std_logic_vector(7 downto 0) := X"00";
           c1_o, c2_o, c3_o : out std_logic_vector(7 downto 0);
           a1_o, a2_o : out std_logic;
           check_1, check_2, check_3 : out boolean );
end cover16;

architecture test of cover16 is
    signal a1, a2 : std_logic;
    signal c1, c2, c3 : std_logic_vector(7 downto 0);
begin

    c1 <= d and d;
    c2 <= b and d;
    c3 <= d and b;
    a1 <= and d;
    a2 <= '1' and b;

    c1_o <= c1; c2_o <= c2; c3_o <= c3; a1_o <= a1; a2_o <= a2;

    check_1 <= c1 = d and c2 = (d and (7 downto 0 => b)) and c3 = c2;
    check_2 <= a1 = (d(0) and d(1) and d(2) and d(3) and d(4) and d(5) and d(6) and d(7));
    check_3 <= a2 = b;

end architecture;
