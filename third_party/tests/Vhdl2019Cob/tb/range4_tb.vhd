entity range4_tb is end entity;
architecture tb of range4_tb is
  signal x : natural range 0 to 10000; signal c1, c2, c3 : boolean;
begin
  dut: entity work.range4 port map (x => x, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 200 loop x <= k * 50; wait for 1 ns;
      assert c1 and c2 and c3 report integer'image(k) severity failure; end loop;
    for k in 95 to 205 loop x <= k; wait for 1 ns; assert c1 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
