entity lrm_cond_inits_tb is end entity;
architecture tb of lrm_cond_inits_tb is
  signal x : integer range -30 to 30 := -7; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_cond_inits port map (x, c1, c2, c3, c4);
  process begin
    for i in -30 to 30 loop
      x <= i; wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
