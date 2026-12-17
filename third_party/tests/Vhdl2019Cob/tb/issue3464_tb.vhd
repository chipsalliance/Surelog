entity issue3464_tb is end entity;
architecture tb of issue3464_tb is
  signal a, b : bit; signal sel : bit_vector(1 downto 0); signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue3464 port map (a => a, b => b, sel => sel, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 15 loop
      a <= '1' when k mod 2 = 1 else '0'; b <= '1' when (k / 2) mod 2 = 1 else '0';
      sel <= "00" when k / 4 = 0 else "01" when k / 4 = 1 else "10" when k / 4 = 2 else "11";
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
