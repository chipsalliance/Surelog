entity attr18_tb is end entity;
architecture tb of attr18_tb is
  signal xi, n : integer range -1000 to 1000; signal yi : natural range 0 to 2; signal c1, c2, c3 : boolean;
begin
  dut: entity work.attr18 port map (xi => xi, n => n, yi => yi, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 20 loop xi <= k * 97 - 1000; n <= 1000 - k * 89; yi <= k mod 3; wait for 1 ns;
      assert c1 and c2 and c3 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
