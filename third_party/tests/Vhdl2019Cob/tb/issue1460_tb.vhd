entity issue1460_tb is end entity;
architecture tb of issue1460_tb is
  signal n : integer range -1000 to 1000; signal c1, c2 : boolean;
begin
  dut: entity work.issue1460 port map (n => n, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 20 loop n <= 1000 - k * 89; wait for 1 ns;
      assert c1 and c2 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
