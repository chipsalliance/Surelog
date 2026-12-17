entity conv9_tb is end entity;
architecture tb of conv9_tb is
  signal a, b, c : integer range -1000 to 1000; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.conv9 port map (a => a, b => b, c => c, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 20 loop a <= k * 37 - 300; b <= 500 - k * 41; c <= (k * k) mod 900 - 450; wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
