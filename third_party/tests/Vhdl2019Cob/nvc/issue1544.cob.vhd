-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1544.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: an array of UNCONSTRAINED std_logic_vector, fully
-- constrained at the object (ram_t(0 to 15)(31 downto 0)) and initialised
-- by a named aggregate -- a ROM.  The upstream printed it with
-- to_string; here an `in` port reads it, and check_<n> ports are TRUE for
-- every address.
library ieee;
use     ieee.std_logic_1164.all;
use     ieee.numeric_std.all;

entity issue1544 is
  port ( addr : in natural range 0 to 15 := 0;
         dout : out std_logic_vector(31 downto 0);
         check_1, check_2 : out boolean );
end entity;

architecture a of issue1544 is
  type ram_t is array(natural range <>) of std_logic_vector;
  signal ram : ram_t(0 to 15)(31 downto 0) := (
     0 => x"00000000",
     1 => x"01010101",
     2 => x"02020202",
     3 => x"03030303",
     4 => x"04040404",
     5 => x"05050505",
     6 => x"06060606",
     7 => x"07070707",
     8 => x"08080808",
     9 => x"09090909",
    10 => x"0A0A0A0A",
    11 => x"0B0B0B0B",
    12 => x"0C0C0C0C",
    13 => x"0D0D0D0D",
    14 => x"0E0E0E0E",
    15 => x"0F0F0F0F"
  );
  signal d : std_logic_vector(31 downto 0);
begin
  d <= ram(addr);
  dout <= d;
  check_1 <= unsigned(d(7 downto 0)) = addr
             and d(15 downto 8) = d(7 downto 0)
             and d(31 downto 16) = d(15 downto 0);
  check_2 <= ram'length = 16 and ram(10) = x"0A0A0A0A";
end architecture;
