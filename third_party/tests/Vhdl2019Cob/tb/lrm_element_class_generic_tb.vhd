library ieee; use ieee.numeric_bit.all;
entity lrm_element_class_generic_tb is end entity;
architecture tb of lrm_element_class_generic_tb is
  signal s : natural range 0 to 4 := 2; signal d : natural range 0 to 9 := 7;
  signal b : bit_vector(0 to 3) := "1101";
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_element_class_generic port map (s, d, b, c1, c2, c3, c4);
  process begin
    for i in 0 to 4 loop
      for j in 0 to 9 loop
        for k in 0 to 15 loop
          s <= i; d <= j; b <= bit_vector(to_unsigned(k, 4)); wait for 1 ns;
          assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) & " " & integer'image(k) severity failure;
        end loop;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
