entity real5_tb is end entity;
architecture tb of real5_tb is
  signal a, b, c : integer range -100 to 100 := 0;
  signal c1, c2, c3, c4, c5, c6, c7 : boolean;
begin
  dut: entity work.real5 port map (a => a, b => b, c => c, check_1 => c1, check_2 => c2,
    check_3 => c3, check_4 => c4, check_5 => c5, check_6 => c6, check_7 => c7);
  process begin
    for i in -3 to 3 loop for j in -3 to 3 loop for k in -3 to 3 loop
      a <= i * 31; b <= j * 17; c <= k * 29; wait for 1 ns;
      assert c1 and c2 and c3 and c4 and c5 and c6 and c7 report integer'image(i) & integer'image(j) & integer'image(k) severity failure;
    end loop; end loop; end loop;
    a <= 1; b <= 2; c <= 3; wait for 1 ns;
    assert c1 and c2 and c3 and c4 and c5 and c6 and c7 severity failure;
    a <= 100; b <= -100; c <= 100; wait for 1 ns;
    assert c1 and c2 and c3 and c4 and c5 and c6 and c7 severity failure;
    wait;
  end process;
end architecture;
