library ieee; use ieee.numeric_bit.all;
entity view1p_tb is end entity;
architecture tb of view1p_tb is
  signal x, y : bit_vector(7 downto 0) := x"00"; signal c1, c2 : boolean;
begin
  dut: entity work.view1p port map (x, y, c1, c2);
  process begin
    for i in 0 to 255 loop
      x <= bit_vector(to_unsigned(i, 8));
      wait for 1 ns; assert c1 and c2 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
