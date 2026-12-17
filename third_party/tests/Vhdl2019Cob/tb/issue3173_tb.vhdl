library ieee; use ieee.std_logic_1164.all;
entity issue3173_tb is end entity;
architecture tb of issue3173_tb is
  signal r : std_logic; signal c1 : boolean;
begin
  dut: entity work.issue3173 port map (ready => r, check_1 => c1);
  process begin
    r <= '0'; wait for 1 ns; assert c1 severity failure;
    r <= '1'; wait for 1 ns; assert c1 severity failure; wait;
  end process;
end architecture;
