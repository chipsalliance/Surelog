library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity cover16_tb is end entity;
architecture tb of cover16_tb is
  signal b : std_logic; signal d : std_logic_vector(7 downto 0); signal c1, c2, c3 : boolean;
begin
  dut: entity work.cover16 port map (b => b, d => d, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 511 loop b <= '1' when k >= 256 else '0'; d <= std_logic_vector(to_unsigned(k mod 256, 8)); wait for 1 ns;
      assert c1 and c2 and c3 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
