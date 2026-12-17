library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue3223_tb is end entity;
architecture tb of issue3223_tb is
  signal v, r : std_logic; signal d : std_logic_vector(7 downto 0); signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue3223 port map (a_valid => v, a_data => d, rdy_in => r, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 40 loop
      v <= '1' when k mod 2 = 1 else '0'; r <= '1' when k mod 3 = 1 else '0';
      d <= std_logic_vector(to_unsigned((k * 37) mod 256, 8));
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
