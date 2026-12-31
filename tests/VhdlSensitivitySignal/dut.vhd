-- Each name of a sensitivity list denotes a signal (LRM 10.2, 11.3).  nvc
-- 1.23.1 rejects the three marked lines ("name ... in sensitivity list is
-- not a signal"); the rest is legal.
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  generic (G : natural := 1);
  port (a : in std_logic;
        v : in std_logic_vector(3 downto 0);
        b : out std_logic);
end entity;

architecture rtl of dut is
  constant c : natural := 4;
  signal s : std_logic;
  alias sa : std_logic is s;
begin
  p0 : process (c)                                        -- error
  begin
  end process;
  p1 : process (G)                                        -- error
  begin
  end process;
  p2 : process (a, s, sa, v(0), v, s'delayed)
  begin
    b <= a;
  end process;
  p3 : process
    variable x : std_logic;
  begin
    wait on a, s;
    wait on x;                                            -- error
  end process;
end architecture;
