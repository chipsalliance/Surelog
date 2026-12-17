entity issue1607_tb is end entity;
architecture tb of issue1607_tb is
  signal d : integer range -1000 to 1000 := 0; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue1607 port map (d, c1, c2, c3);
  process begin
    for k in 0 to 40 loop
      d <= (k * 157) mod 2001 - 1000;
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
