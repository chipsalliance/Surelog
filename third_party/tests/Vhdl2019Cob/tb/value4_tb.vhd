entity value4_tb is end entity;
architecture tb of value4_tb is
  signal s : bit_vector(1 to 3) := "000"; signal c1, c2 : boolean;
begin
  dut: entity work.value4 port map (s => s, check_1 => c1, check_2 => c2);
  process
    variable v : bit_vector(1 to 3);
  begin
    for k in 0 to 7 loop
      for j in 1 to 3 loop
        v(j) := '1' when (k / 2 ** (3 - j)) mod 2 = 1 else '0';
      end loop;
      s <= v;
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
