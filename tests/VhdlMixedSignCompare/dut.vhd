-- #4915: std_logic_arith compares UNSIGNED with SIGNED by value: the
-- model widens the unsigned operand by a zero bit and compares signed.
-- nvc 1.23.1: l4="0111", r3="111" gives eq=false lt=false; l4="0001",
-- r3="111" gives eq=false lt=false.
library ieee;
use ieee.std_logic_1164.all;
use ieee.std_logic_arith.all;

entity cmpx is
  port (l4 : in std_logic_vector(3 downto 0);
        r3 : in std_logic_vector(2 downto 0);
        eq : out boolean;
        lt : out boolean);
end cmpx;

architecture a of cmpx is
begin
  eq <= unsigned(l4) = signed(r3);
  lt <= unsigned(l4) < signed(r3);
end a;
