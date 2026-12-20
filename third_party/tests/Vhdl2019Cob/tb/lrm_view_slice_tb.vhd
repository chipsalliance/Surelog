library ieee; use ieee.numeric_bit.all;
entity lrm_view_slice_tb is end entity;
architecture tb of lrm_view_slice_tb is
  signal a : integer range 0 to 255 := 20; signal m : bit_vector(0 to 4) := "10110";
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_view_slice port map (a, m, c1, c2, c3);
  process begin
    for i in 0 to 255 loop
      for j in 0 to 31 loop
        a <= i; m <= bit_vector(to_unsigned(j, 5)); wait for 1 ns;
        assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
