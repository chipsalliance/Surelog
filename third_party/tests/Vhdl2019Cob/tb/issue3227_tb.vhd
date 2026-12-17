library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue3227_tb is end entity;
architecture tb of issue3227_tb is
  signal v, r0, r1 : std_logic := '0'; signal d : std_logic_vector(7 downto 0) := x"00"; signal c1, c2 : boolean;
begin
  dut: entity work.issue3227 port map (valid => v, r0 => r0, r1 => r1, data => d, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 15 loop
      v <= '1' when k mod 2 = 1 else '0'; r0 <= '1' when k mod 4 >= 2 else '0'; r1 <= '1' when k >= 8 else '0';
      d <= std_logic_vector(to_unsigned(k * 23, 8));
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
