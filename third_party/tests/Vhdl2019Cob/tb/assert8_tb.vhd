entity assert8_tb is end entity;
architecture tb of assert8_tb is
  signal i, o1, o2 : bit; signal c1, c2, c3 : boolean;
begin
  dut: entity work.assert8 port map (i, o1, o2, c1, c2, c3);
  process begin
    for k in 0 to 3 loop
      i <= '1' when k mod 2 = 1 else '0';
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
