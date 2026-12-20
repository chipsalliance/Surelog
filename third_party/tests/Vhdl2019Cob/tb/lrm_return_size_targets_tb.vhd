library ieee; use ieee.numeric_bit.all;
entity lrm_return_size_targets_tb is end entity;
architecture tb of lrm_return_size_targets_tb is
  signal x : bit_vector(0 to 2) := "110"; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_return_size_targets port map (x, c1, c2, c3, c4);
  process begin
    for i in 0 to 7 loop
      x <= bit_vector(to_unsigned(i, 3)); wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
