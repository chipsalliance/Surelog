library ieee; use ieee.numeric_bit.all;
entity lrm_cond_analysis_local_tb is end entity;
architecture tb of lrm_cond_analysis_local_tb is
  signal x : integer range 0 to 99 := 1; signal b : bit_vector(7 downto 0) := x"5A";
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_cond_analysis_local port map (x, b, c1, c2, c3);
  process begin
    for i in 0 to 99 loop
      x <= i; b <= bit_vector(to_unsigned(i * 3, 8));
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
