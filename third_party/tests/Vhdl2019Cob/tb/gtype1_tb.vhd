entity gtype1_tb is end entity;
architecture tb of gtype1_tb is
  signal a : integer range -1000 to 1000 := 0; signal b : bit_vector(1 downto 0) := "00"; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.gtype1 port map (a, b, c1, c2, c3, c4);
  process begin
    for k in 0 to 40 loop
      a <= (k * 157) mod 2001 - 1000; b <= bit'val(k mod 2) & bit'val((k / 2) mod 2);
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
