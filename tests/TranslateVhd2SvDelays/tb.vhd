-- A testbench of delays -vhd2sv translates (Surelog #5056): a clock
-- generator and a reset waveform of concurrent assignments, a stimulus
-- waveform of a process that runs once, and a counter under test.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity counter is
  port (clk, rst, en : in std_logic; q : out unsigned(3 downto 0));
end entity;

architecture rtl of counter is
  signal r : unsigned(3 downto 0) := (others => '0');
begin
  process (clk, rst)
  begin
    if rst = '1' then
      r <= (others => '0');
    elsif rising_edge(clk) then
      if en = '1' then
        r <= r + 1;
      end if;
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
  signal rst : std_logic;
  signal en : std_logic := '0';
  signal q : unsigned(3 downto 0);
begin
  dut : entity work.counter port map (clk => clk, rst => rst, en => en, q => q);

  clk <= not clk after 5 ns;
  rst <= '1', '0' after 12 ns;

  stimulus : process
  begin
    en <= '1' after 20 ns, '0' after 61 ns, '1' after 80 ns;
    wait;
  end process;

  check : process
  begin
    wait until rising_edge(clk);
    report "q = " & integer'image(to_integer(q));
    if q = 6 then
      std.env.finish;
    end if;
  end process;
end architecture;
