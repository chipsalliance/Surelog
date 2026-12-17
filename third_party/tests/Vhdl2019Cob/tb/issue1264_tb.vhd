entity issue1264_tb is end entity;
architecture tb of issue1264_tb is
  signal a : natural range 0 to 1000 := 0; signal y : natural; signal c1, c2 : boolean;
begin
  dut: entity work.issue1264 port map (a, y, c1, c2);
  process begin
    for k in 0 to 40 loop
      a <= (k * 157) mod 1001;
      wait for 1 ns; assert c1 and c2 and y = a report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
