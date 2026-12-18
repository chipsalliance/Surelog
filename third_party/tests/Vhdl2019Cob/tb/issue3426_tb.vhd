library ieee; use ieee.numeric_bit.all;
entity issue3426_tb is end entity;
architecture tb of issue3426_tb is
  signal i : bit_vector(3 downto 0) := "0000"; signal r : bit; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue3426 port map (i, r, c1, c2, c3, c4);
  process begin
    for k in 0 to 15 loop
      i <= bit_vector(to_unsigned(k, 4));
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
