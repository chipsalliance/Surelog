entity func22_tb is end entity;
architecture tb of func22_tb is
  signal s1 : integer range 1 to 5 := 1; signal s2 : integer range 7 to 12 := 7;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.func22 port map (sel1 => s1, sel2 => s2, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 11 loop s1 <= 1 + k mod 5; s2 <= 7 + k mod 6; wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
