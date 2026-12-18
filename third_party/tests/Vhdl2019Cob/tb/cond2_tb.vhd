library ieee; use ieee.numeric_bit.all;
entity cond2_tb is end entity;
architecture tb of cond2_tb is
  signal k : bit_vector(3 downto 0) := "0000"; signal idx : natural; signal c1, c2, c3 : boolean;
begin
  dut: entity work.cond2 port map (k, idx, c1, c2, c3);
  process begin
    for i in 0 to 15 loop
      k <= bit_vector(to_unsigned(i, 4));
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
