-- A testbench of the kind -vhd2sv translates (Surelog #5056): a clock and
-- a reset from a process of waits, a counter under test, and a checker
-- that reports, asserts and finishes.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity counter is
  port (clk, rst : in std_logic; q : out unsigned(3 downto 0));
end entity;

architecture rtl of counter is
  signal r : unsigned(3 downto 0);
begin
  process (clk, rst)
  begin
    if rst = '1' then
      r <= (others => '0');
    elsif rising_edge(clk) then
      r <= r + 1;
    end if;
  end process;
  q <= r;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb is
end entity;

architecture sim of tb is
  signal clk : std_logic := '0';
  signal rst : std_logic := '1';
  signal q : unsigned(3 downto 0);
  signal seen : integer := 0;
begin
  dut : entity work.counter port map (clk => clk, rst => rst, q => q);

  clock : process
  begin
    clk <= '1';
    wait for 5 ns;
    clk <= '0';
    wait for 5 ns;
  end process;

  reset : process
  begin
    wait for 12 ns;
    rst <= '0';
    wait;
  end process;

  check : process
    variable k : integer := 0;
  begin
    wait until rst = '0';
    report "out of reset";
    while k < 5 loop
      wait until rising_edge(clk);
      k := k + 1;
    end loop;
    seen <= to_integer(q);
    report "seen before the wait = " & integer'image(seen);
    wait for 1 ns;
    report "seen = " & integer'image(seen);
    assert seen = 5 report "the counter is not at 5" severity error;
    assert q = 4 report "q is not 4" severity warning;
    std.env.finish;
  end process;
end architecture;
