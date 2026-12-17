entity issue856_tb is end entity;
architecture tb of issue856_tb is
  signal k : natural range 0 to 15; signal c1, c2 : boolean;
begin
  dut: entity work.issue856 port map (k => k, check_1 => c1, check_2 => c2);
  process begin
    for i in 0 to 15 loop k <= i; wait for 1 ns; assert c1 and c2 report integer'image(i) severity failure; end loop; wait;
  end process;
end architecture;
