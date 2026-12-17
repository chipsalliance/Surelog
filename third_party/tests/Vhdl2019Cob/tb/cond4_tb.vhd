entity cond4_tb is end entity;
architecture tb of cond4_tb is
  signal a : bit_vector(3 downto 0); signal c1, c2 : boolean;
begin
  dut: entity work.cond4 port map (a => a, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 15 loop
      case k mod 4 is when 0 => a <= "0000"; when 1 => a <= "1010"; when 2 => a <= "0111"; when others => a <= "1100"; end case;
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
