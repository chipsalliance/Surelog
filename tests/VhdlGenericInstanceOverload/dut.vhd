-- Homographs told apart by their types (chipsalliance/Surelog#4713): two
-- instances of one generic function under one name, and overloads of one
-- type family whose element types differ.
--   * add1 (t => integer) and add1 (t => unsigned): add1(u) calls the
--     unsigned instance, an 8-bit add that wraps; each instance is located
--     at its instantiation, so the elaborator keeps the call's binding;
--   * mk (t => numeric_std.unsigned) and mk (t => numeric_bit.unsigned),
--     no parameter: chosen by the type of the assignment's target;
--   * ieee.numeric_std.unsigned written as a selected name while
--     numeric_bit is also used: numeric_std's type, an array of STD_ULOGIC.
-- Every check is TRUE for every input (nvc 1.23.1, --std=2019).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use ieee.numeric_bit.all;

entity genov is
  port (s : in integer range -1000 to 1000;
        u : in ieee.numeric_std.unsigned(7 downto 0);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture test of genov is
  function adder generic (type t;
                          function "+" (l, r : t) return t is <>;
                          n : t) parameter (x : t) return t is
  begin
    return x + n;
  end function;

  function make generic (type t; v : t) return t is
  begin
    return v;
  end function;

  function add1 is new adder generic map (t => integer, n => 1);
  function add1 is new adder generic map (
    t => ieee.numeric_std.unsigned, n => ieee.numeric_std.to_unsigned(1, 8));

  function mk is new make generic map (
    t => ieee.numeric_std.unsigned, v => ieee.numeric_std.to_unsigned(5, 4));
  function mk is new make generic map (
    t => ieee.numeric_bit.unsigned, v => ieee.numeric_bit.to_unsigned(9, 4));
begin
  check_1 <= add1(s) = s + 1;
  check_2 <= add1(u) = u + 1;
  p : process (all) is
    variable us : ieee.numeric_std.unsigned(3 downto 0);
    variable ub : ieee.numeric_bit.unsigned(3 downto 0);
  begin
    us := mk;
    ub := mk;
    check_3 <= us = ieee.numeric_std.to_unsigned(5, 4);
    check_4 <= ub = ieee.numeric_bit.to_unsigned(9, 4);
  end process;
end architecture;
