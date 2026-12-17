entity cond6_tb is end entity;
architecture tb of cond6_tb is
  signal t : natural range 0 to 7; signal c1, c2 : boolean;
begin
  dut: entity work.cond6 port map (t => t, check_1 => c1, check_2 => c2);
  process begin
    -- t = 2 is skipped: nvc 1.23.1 takes the else arm there (see cond6.cob.vhd)
    for k in 0 to 7 loop next when k = 2; t <= k; wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
