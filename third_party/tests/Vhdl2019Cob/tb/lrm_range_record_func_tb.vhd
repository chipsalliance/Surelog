library ieee; use ieee.numeric_bit.all;
entity lrm_range_record_func_tb is end entity;
architecture tb of lrm_range_record_func_tb is
  signal u : bit_vector(0 to 7) := x"3C"; signal d : bit_vector(11 downto 4) := x"A6";
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_range_record_func port map (u, d, c1, c2, c3, c4);
  process begin
    for i in 0 to 255 loop
      u <= bit_vector(to_unsigned(i, 8)); d <= bit_vector(to_unsigned((i * 77 + 13) mod 256, 8)); wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
