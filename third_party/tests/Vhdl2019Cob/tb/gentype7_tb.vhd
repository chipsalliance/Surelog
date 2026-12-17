entity gentype7_tb is end entity;
architecture tb of gentype7_tb is
  signal n : integer range -1000 to 1000; signal bv : bit_vector(1 to 3); signal k : integer range -100 to 100;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.gentype7 port map (n => n, bv => bv, k => k, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for j in 0 to 15 loop n <= j * 37 - 300; bv <= (1 => bit'val(j mod 2), 2 => bit'val((j / 2) mod 2), 3 => bit'val((j / 4) mod 2)); k <= j * 11 - 80; wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(j) severity failure; end loop; wait;
  end process;
end architecture;
