library ieee; use ieee.numeric_bit.all;
entity clone2_tb is end entity;
architecture tb of clone2_tb is
  signal d : bit; signal n : bit_vector(3 downto 0) := "0000"; signal y : bit_vector(1 to 5); signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.clone2 port map (d, n, y, c1, c2, c3, c4);
  process begin
    for k in 0 to 31 loop
      d <= '1' when k >= 16 else '0'; n <= bit_vector(to_unsigned(k mod 16, 4));
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
