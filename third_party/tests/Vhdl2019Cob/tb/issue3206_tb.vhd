library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue3206_tb is end entity;
architecture tb of issue3206_tb is
  signal v, r : std_logic; signal d : std_logic_vector(7 downto 0); signal c1, c2 : boolean;
begin
  dut: entity work.issue3206 port map (valid => v, data => d, ready => r, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 31 loop v <= '1' when k mod 2 = 1 else '0'; r <= '1' when k mod 4 >= 2 else '0';
      d <= std_logic_vector(to_unsigned(k * 37 mod 256, 8)); wait for 1 ns;
      assert c1 and c2 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
