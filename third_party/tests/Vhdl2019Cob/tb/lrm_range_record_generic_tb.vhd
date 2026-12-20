library ieee; use ieee.numeric_bit.all;
entity lrm_range_record_generic_tb is end entity;
architecture tb of lrm_range_record_generic_tb is
  signal k : integer range 0 to 15 := 2; signal v4 : bit_vector(1 to 4) := "1011";
  signal v3 : bit_vector(0 to 2) := "110"; signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_range_record_generic port map (k, v4, v3, c1, c2, c3);
  process begin
    for i in 0 to 15 loop
      for j in 0 to 7 loop
        k <= i; v4 <= bit_vector(to_unsigned((i + j) mod 16, 4)); v3 <= bit_vector(to_unsigned(j, 3));
        wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
