-- expression ::= condition_operator primary | logical_expression (LRM
-- 2008 9.1): `?? x` is a whole expression, never an operand.  nvc 1.23.1
-- rejects the marked lines; the rest is legal.
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (clk, a, b : in std_logic;
        q1, q2, q3, q4, q5 : out std_logic);
end entity;

architecture rtl of dut is
begin
  process (clk)
  begin
    if ?? a and b = '1' then                                  -- error
      q1 <= '1';
    end if;
    if rising_edge(clk) and ?? b then                         -- error
      q2 <= '1';
    end if;
    if ?? a then
      q3 <= '1';
    end if;
    if rising_edge(clk) and (?? b) then
      q4 <= '1';
    end if;
    if (?? a) or (?? b) then
      q5 <= '1';
    end if;
  end process;
end architecture;
