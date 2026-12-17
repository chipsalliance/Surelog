entity issue1274_tb is end entity;
architecture tb of issue1274_tb is
  signal i : natural range 0 to 24; signal j : natural range 0 to 3; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue1274 port map (i => i, j => j, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 99 loop i <= k / 4; j <= k mod 4; wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
