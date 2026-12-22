library ieee; use ieee.numeric_bit.all;
entity lrm_view_individual_assoc_tb is end entity;
architecture tb of lrm_view_individual_assoc_tb is
  signal a : integer range 0 to 255 := 90; signal e : bit_vector(0 to 2) := "101";
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_view_individual_assoc port map (a, e, c1, c2, c3, c4);
  process begin
    for i in 0 to 255 loop
      for j in 0 to 7 loop
        a <= i; e <= bit_vector(to_unsigned(j, 3)); wait for 1 ns;
        assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
