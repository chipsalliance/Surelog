entity lcs2016_02_tb is end entity;
architecture tb of lcs2016_02_tb is
  signal a, b : integer range -1000 to 1000 := 0; signal y : integer; signal c1, c2, c3 : boolean;
begin
  dut: entity work.lcs2016_02 port map (a, b, y, c1, c2, c3);
  process begin
    for i in -5 to 5 loop
      for j in -3 to 3 loop
        a <= i * 197; b <= j * 331;
        wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    a <= 1000; b <= -1000; wait for 1 ns; assert c1 and c2 and c3 severity failure;
    wait;
  end process;
end architecture;
