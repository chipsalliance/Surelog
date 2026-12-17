entity cover15_tb is end entity;
architecture tb of cover15_tb is
  signal t : integer range 0 to 63; signal c1, c2 : boolean;
begin
  dut: entity work.cover15 port map (t => t, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 63 loop t <= k; wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
