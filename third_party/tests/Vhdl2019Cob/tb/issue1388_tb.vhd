library ieee; use ieee.std_logic_1164.all;
entity issue1388_tb is end entity;
architecture tb of issue1388_tb is
  signal a : std_logic_vector(15 to 20); signal p : integer_vector(4 to 5);
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue1388 port map (a_i => a, p_i => p, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 20 loop
      case k mod 3 is when 0 => a <= "X-U01L"; when 1 => a <= "110100"; when others => a <= "0ZW1HL"; end case;
      p <= (k, 100 - k);
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
