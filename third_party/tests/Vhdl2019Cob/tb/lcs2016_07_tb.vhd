entity lcs2016_07_tb is end entity;
architecture tb of lcs2016_07_tb is
  signal a : integer range -100 to 100 := 0; signal b : bit := '0'; signal y : integer; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lcs2016_07 port map (a, b, y, c1, c2, c3, c4);
  process begin
    for k in 0 to 40 loop
      a <= (k * 37) mod 201 - 100; b <= bit'val(k mod 2);
      wait for 1 ns; assert c1 and c2 and c3 and c4 and y = 2 * a report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
