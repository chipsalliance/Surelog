entity issue1381_tb is end entity;
architecture tb of issue1381_tb is
  signal h : natural range 0 to 23 := 0; signal d : natural range 0 to 6 := 0; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue1381 port map (h => h, d => d, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 30 loop
      h <= (k * 7) mod 24; d <= k mod 7;
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
