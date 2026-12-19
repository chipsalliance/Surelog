entity unique3_tb is end entity;
architecture tb of unique3_tb is
  signal a, b, o1, o2 : bit; signal c1, c2, c3 : boolean;
begin
  dut: entity work.unique3 port map (a, b, o1, o2, c1, c2, c3);
  process begin
    for i in 0 to 3 loop
      a <= '1' when i mod 2 = 1 else '0';
      b <= '1' when i / 2 = 1 else '0';
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
