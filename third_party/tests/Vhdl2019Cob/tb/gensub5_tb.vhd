entity gensub5_tb is end entity;
architecture tb of gensub5_tb is
  signal k : natural range 0 to 3 := 0; signal c1, c2, c3 : boolean;
begin
  dut: entity work.gensub5 port map (k => k, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for i in 0 to 3 loop k <= i; wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) severity failure; end loop;
    wait;
  end process;
end architecture;
