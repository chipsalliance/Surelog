entity gensub4_tb is end entity;
architecture tb of gensub4_tb is
  signal s : natural range 0 to 5 := 0; signal c1, c2, c3 : boolean;
begin
  dut: entity work.gensub4 port map (s => s, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 5 loop s <= k; wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure; end loop;
    wait;
  end process;
end architecture;
