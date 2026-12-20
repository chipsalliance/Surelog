library ieee; use ieee.numeric_bit.all;
entity lrm_inferred_constraints_tb is end entity;
architecture tb of lrm_inferred_constraints_tb is
  signal d : bit_vector(7 downto 0) := x"5C"; signal k : natural range 0 to 15 := 9;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_inferred_constraints port map (d, k, c1, c2, c3, c4);
  process begin
    for i in 0 to 255 loop
      for j in 0 to 7 loop
        d <= bit_vector(to_unsigned(i, 8)); k <= j * 2 + 1; wait for 1 ns;
        assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
