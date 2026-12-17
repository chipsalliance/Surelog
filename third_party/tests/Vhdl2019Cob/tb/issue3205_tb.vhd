library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue3205_tb is end entity;
architecture tb of issue3205_tb is
  signal sv, mr : std_logic := '0'; signal sd : std_logic_vector(7 downto 0) := x"00"; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue3205 port map (s_valid => sv, m_ready => mr, s_data => sd, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 15 loop
      sv <= '1' when k mod 2 = 1 else '0'; mr <= '1' when k mod 4 >= 2 else '0'; sd <= std_logic_vector(to_unsigned(k * 17, 8));
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
