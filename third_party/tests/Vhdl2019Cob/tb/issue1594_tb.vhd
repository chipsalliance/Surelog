entity issue1594_tb is end entity;
architecture tb of issue1594_tb is
  signal d8 : bit_vector(7 downto 0) := x"00"; signal d16 : bit_vector(15 downto 0) := x"0000"; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue1594 port map (d8, d16, c1, c2, c3);
  process begin
    for k in 0 to 40 loop
      for j in 0 to 7 loop d8(j) <= bit'val(((k * 13) / 2 ** j) mod 2); end loop;
      for j in 0 to 15 loop d16(j) <= bit'val(((k * 1031) / 2 ** j) mod 2); end loop;
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
