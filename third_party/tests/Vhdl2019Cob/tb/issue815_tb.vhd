entity issue815_tb is end entity;
architecture tb of issue815_tb is
  signal sel : bit; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue815 port map (sel => sel, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    sel <= '0'; wait for 1 ns; assert c1 and c2 and c3 severity failure;
    sel <= '1'; wait for 1 ns; assert c1 and c2 and c3 severity failure; wait;
  end process;
end architecture;
