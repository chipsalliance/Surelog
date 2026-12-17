entity view6_tb is end entity;
architecture tb of view6_tb is
  signal a, b : natural range 0 to 1000; signal c1, c2 : boolean;
begin
  dut: entity work.view6 port map (a => a, b => b, check_1 => c1, check_2 => c2);
  process begin
    for n in 0 to 20 loop a <= n * 37; b <= 990 - n * 41; wait for 1 ns;
      assert c1 and c2 report integer'image(n) severity failure; end loop; wait;
  end process;
end architecture;
