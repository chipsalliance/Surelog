library ieee; use ieee.numeric_bit.all;
entity issue708_tb is end entity;
architecture tb of issue708_tb is
  signal a : bit_vector(3 downto 0) := "0000"; signal e : integer range 0 to 15 := 0; signal d : integer; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue708 port map (a, e, d, c1, c2, c3);
  process begin
    for i in 0 to 15 loop
      for j in 0 to 15 loop
        a <= bit_vector(to_unsigned(i, 4)); e <= j;
        wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
