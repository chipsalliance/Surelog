entity issue1393_tb is end entity;
architecture tb of issue1393_tb is
  signal x : bit_vector(3 downto 0); signal z : bit_vector(1 downto 0); signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue1393 port map (x => x, z => z, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for n in 0 to 63 loop
      for b in 0 to 3 loop x(b) <= bit'val((n / 2 ** b) mod 2); end loop;
      for b in 0 to 1 loop z(b) <= bit'val((n / 2 ** (b + 4)) mod 2); end loop;
      wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(n) severity failure; end loop; wait;
  end process;
end architecture;
