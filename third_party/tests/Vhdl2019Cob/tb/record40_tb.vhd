entity record40_tb is end entity;
architecture tb of record40_tb is
  signal k : integer range 0 to 7 := 1; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.record40 port map (k, c1, c2, c3, c4);
  process begin
    for i in 0 to 7 loop
      k <= i; wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
