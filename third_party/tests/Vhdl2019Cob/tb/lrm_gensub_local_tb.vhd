library ieee; use ieee.numeric_bit.all;
entity lrm_gensub_local_tb is end entity;
architecture tb of lrm_gensub_local_tb is
  signal x : integer range -100 to 100 := 2; signal b : bit_vector(3 downto 0) := "1010";
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_gensub_local port map (x, b, c1, c2, c3);
  process begin
    for i in -100 to 100 loop
      x <= i; b <= bit_vector(to_unsigned((i + 100) mod 16, 4));
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
