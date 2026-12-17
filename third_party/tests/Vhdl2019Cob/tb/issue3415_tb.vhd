library ieee; use ieee.numeric_bit.all;
entity issue3415_tb is end entity;
architecture tb of issue3415_tb is
  signal v : bit; signal a : bit_vector(15 downto 0); signal c1, c2 : boolean;
begin
  dut: entity work.issue3415 port map (valid => v, addr => a, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 40 loop
      v <= '1' when k mod 3 /= 0 else '0'; a <= bit_vector(to_unsigned((k * 4099) mod 65536, 16));
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
