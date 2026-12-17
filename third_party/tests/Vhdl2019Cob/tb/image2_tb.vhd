entity image2_tb is end entity;
architecture tb of image2_tb is
  signal sel : boolean; signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.image2 port map (sel => sel, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4, check_5 => c5);
  process begin
    for k in 0 to 3 loop sel <= k mod 2 = 0; wait for 1 ns;
      assert c1 and c2 and c3 and c4 and c5 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
