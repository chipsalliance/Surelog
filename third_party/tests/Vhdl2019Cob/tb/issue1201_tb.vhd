entity issue1201_tb is end entity;
architecture tb of issue1201_tb is
  signal sel : bit_vector(2 downto 0) := "000"; signal in0, in1, in2, y : bit_vector(7 downto 0) := x"00"; signal c1, c2 : boolean;
begin
  dut: entity work.issue1201 port map (sel, in0, in1, in2, y, c1, c2);
  process begin
    in0 <= x"11"; in1 <= x"22"; in2 <= x"44";
    for k in 0 to 7 loop
      for j in 0 to 2 loop sel(j) <= bit'val((k / 2 ** j) mod 2); end loop;
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop;
    sel <= "110"; wait for 1 ns; assert y = x"22" severity failure;
    sel <= "000"; wait for 1 ns; assert y = x"11" severity failure;
    wait;
  end process;
end architecture;
