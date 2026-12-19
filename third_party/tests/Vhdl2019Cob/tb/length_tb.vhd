entity length_tb is end entity;
architecture tb of length_tb is
  signal x : natural range 0 to 255 := 0; signal y : natural; signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.length port map (x, y, c1, c2, c3, c4, c5);
  process begin
    for i in 0 to 255 loop
      x <= i;
      wait for 1 ns; assert c1 and c2 and c3 and c4 and c5 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
