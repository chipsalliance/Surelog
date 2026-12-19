library ieee; use ieee.numeric_bit.all;
entity modeviews_top_tb is end entity;
architecture tb of modeviews_top_tb is
  signal i, o : bit_vector(3 downto 0) := "0000"; signal c1, c2, c3 : boolean;
begin
  dut: entity work.modeviews_top port map (i, o, c1, c2, c3);
  process begin
    for k in 0 to 15 loop
      i <= bit_vector(to_unsigned(k, 4));
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
