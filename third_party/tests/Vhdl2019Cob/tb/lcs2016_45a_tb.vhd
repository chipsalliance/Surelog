library ieee; use ieee.numeric_bit.all;
entity lcs2016_45a_tb is end entity;
architecture tb of lcs2016_45a_tb is
  signal x, y, rc : bit_vector(3 downto 0) := "0000"; signal c1, c2, c3 : boolean;
begin
  dut: entity work.lcs2016_45a port map (x, y, rc, c1, c2, c3);
  process begin
    for i in 0 to 15 loop
      for j in 0 to 15 loop
        x <= bit_vector(to_unsigned(i, 4)); y <= bit_vector(to_unsigned(j, 4));
        wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
