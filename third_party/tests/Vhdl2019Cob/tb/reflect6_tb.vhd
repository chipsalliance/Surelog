entity reflect6_tb is end entity;
architecture tb of reflect6_tb is
  signal k : integer range -1 to 1; signal bits : bit_vector(2 downto 0); signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.reflect6 port map (k => k, bits => bits, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for n in 0 to 23 loop k <= n mod 3 - 1; bits <= (2 => bit'val((n/3) mod 2), 1 => bit'val((n/6) mod 2), 0 => bit'val((n/12) mod 2)); wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(n) severity failure; end loop; wait;
  end process;
end architecture;
