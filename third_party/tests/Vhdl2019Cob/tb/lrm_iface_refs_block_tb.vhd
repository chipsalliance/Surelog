library ieee; use ieee.numeric_bit.all;
entity lrm_iface_refs_block_tb is end entity;
architecture tb of lrm_iface_refs_block_tb is
  signal a : bit_vector(3 downto 0) := "0011"; signal b : bit_vector(0 to 5) := "100110";
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_iface_refs_block port map (a, b, c1, c2, c3, c4);
  process begin
    for i in 0 to 15 loop
      for j in 0 to 7 loop
        a <= bit_vector(to_unsigned(i, 4)); b <= bit_vector(to_unsigned(i * 4 + j * 5, 6));
        wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
