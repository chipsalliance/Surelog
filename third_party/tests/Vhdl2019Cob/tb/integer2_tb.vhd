entity integer2_tb is end entity;
architecture tb of integer2_tb is
  signal x, y : integer range -1000000000000 to 1000000000000; signal c1, c2, c3 : boolean;
begin
  dut: entity work.integer2 port map (x => x, y => y, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 20 loop x <= k * 99999999999 - 1000000000000; y <= 1000000000000 - k * 77777777777; wait for 1 ns;
      assert c1 and c2 and c3 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
