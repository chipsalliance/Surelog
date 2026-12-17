entity issue1544_tb is end entity;
architecture tb of issue1544_tb is
  signal addr : natural range 0 to 15; signal c1, c2 : boolean;
begin
  dut: entity work.issue1544 port map (addr => addr, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 15 loop addr <= k; wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
