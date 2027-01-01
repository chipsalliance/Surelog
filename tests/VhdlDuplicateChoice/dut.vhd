-- Each value of the selector is given by one choice only (LRM 10.9,
-- 11.6).  nvc 1.23.1 rejects the four marked lines ("duplicate choice");
-- the rest is legal.
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (s : in bit_vector(1 to 3);
        n : in integer range 0 to 15;
        c : in character;
        o : out bit);
end entity;

architecture rtl of dut is
  type state_t is (idle, run, done);
  signal st : state_t;
  signal t, w, w2 : bit;
begin
  process (s, n, c, st)
  begin
    case s is
      when "100" => t <= '1';
      when "101" => t <= '0';
      when "100" => t <= '1';                             -- error
      when others => null;
    end case;
    case n is
      when 1 | 2 => t <= '1';
      when 3 to 5 => t <= '0';
      when 02 => t <= '0';                                -- error
      when others => null;
    end case;
    case st is
      when idle => t <= '0';
      when run | done => t <= '1';
    end case;
    case c is
      when 'a' | 'A' => t <= '1';
      when others => t <= '0';
    end case;
  end process;
  with st select
    w <= '0' when idle,
         '1' when run,
         '0' when idle | done;                            -- error
  -- A selector that is a literal: nvc does not check its choices.
  with true select
    w2 <= '0' when false | true,
          '1' when true;
  with c select
    o <= '1' when 'x',
         '0' when 'x',                                    -- error
         t when others;
end architecture;
