-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 5.2.3.1).
-- VHDL-2019: the predefined INTEGER spans 64 bits (at least -(2**63 - 1)
-- to 2**63 - 1): `in` ports and signals of integer subtypes wider than
-- 32 bits, constants beyond 2**32, integer'high, and arithmetic -- sums,
-- products, division, mod, rem, comparisons, conversion to and from a
-- 48-bit numeric_bit unsigned -- whose operands and results need more than
-- 32 bits.  The data comes from `in` ports; each check_<n> port is TRUE
-- for every input.
-- EXPECTED TO FAIL: check_1 and check_2 are not proven on read_uhdm's
-- netlist: the port a, of the non-negative 40-bit subtype 0 to 2**40 - 1,
-- is sign-extended in integer expressions (uhdm2rtlil #2396).
library ieee;
use ieee.numeric_bit.all;

entity lrm_integer64 is
    port ( a : in integer range 0 to 2**40 - 1 := 123456789012;
           b : in integer range -2**35 to 2**35 := -9876543210;
           k : in integer range 1 to 1000 := 37;
           check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of lrm_integer64 is
    constant BIG : integer := 2**40;
    constant TOP : integer := integer'high;
    signal s : integer range -2**41 to 2**41 := 0;
    signal u : unsigned(47 downto 0) := (others => '0');
begin
    s <= a + b;
    u <= to_unsigned(a, 48);

    check_1 <= s - b = a and s < BIG + 2**35 and s >= -2**35;
    check_2 <= (a * k) / k = a and (a * k) mod k = 0;
    check_3 <= a mod 2**33 + (a / 2**33) * 2**33 = a and b rem 2**20 = b - (b / 2**20) * 2**20;
    check_4 <= to_integer(u) = a and u(40) = '0' and to_integer(u(39 downto 32)) = a / 2**32;
    check_5 <= TOP > BIG and TOP = 2**62 - 1 + 2**62 and BIG / 2**20 = 2**20;
end architecture;
