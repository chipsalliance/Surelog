entity issue1208_tb is end entity;
architecture tb of issue1208_tb is
  signal am, vs : bit; signal c1, c2 : boolean;
begin
  dut: entity work.issue1208 port map (bm_ack => am, bs_valid => vs, check_1 => c1, check_2 => c2);
  process begin
    am <= '0'; vs <= '0'; wait for 1 ns; assert c1 and c2 severity failure;
    am <= '1'; wait for 1 ns; assert c1 and c2 severity failure;
    vs <= '1'; wait for 1 ns; assert c1 and c2 severity failure;
    am <= '0'; wait for 1 ns; assert c1 and c2 severity failure; wait;
  end process;
end architecture;
