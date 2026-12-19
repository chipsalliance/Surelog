library ieee; use ieee.numeric_bit.all;
entity alias2s_tb is end entity;
architecture tb of alias2s_tb is
  signal x, y : bit_vector(3 downto 0) := x"0"; signal n : natural range 0 to 15 := 0; signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.alias2s port map (x, n, y, c1, c2, c3, c4, c5);
  process begin
    for i in 0 to 15 loop
      x <= bit_vector(to_unsigned(i, 4)); n <= 15 - i;
      wait for 1 ns; assert c1 and c2 and c3 and c4 and c5 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
