entity issue1528_tb is end entity;
architecture tb of issue1528_tb is
  signal d : integer range -1000 to 1000 := 0; signal c1, c2 : boolean;
begin
  dut: entity work.issue1528 port map (d => d, check_1 => c1, check_2 => c2);
  process begin
    for k in -20 to 20 loop d <= k * 49; wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure; end loop;
    wait;
  end process;
end architecture;
