library ieee; use ieee.numeric_bit.all;
entity lcs2016_99_tb is end entity;
architecture tb of lcs2016_99_tb is
  signal x : bit_vector(7 downto 0) := x"00"; signal y : bit_vector(3 downto 0); signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.lcs2016_99 port map (x, y, c1, c2, c3, c4, c5);
  process begin
    for i in 0 to 255 loop
      x <= bit_vector(to_unsigned(i, 8));
      wait for 1 ns; assert c1 and c2 and c3 and c4 and c5 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
