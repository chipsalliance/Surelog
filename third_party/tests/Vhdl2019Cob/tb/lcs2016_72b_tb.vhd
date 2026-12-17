entity lcs2016_72b_tb is end entity;
architecture tb of lcs2016_72b_tb is
  signal a : integer range -1000 to 1000 := 0; signal y : integer; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lcs2016_72b port map (a, y, c1, c2, c3, c4);
  process begin
    for k in 0 to 40 loop
      a <= (k * 157) mod 1997 - 1000;
      wait for 1 ns; assert c1 and c2 and c3 and c4 and y = a + 2 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
