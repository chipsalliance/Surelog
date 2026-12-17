entity driver22_tb is end entity;
architecture tb of driver22_tb is
  signal f0, f1 : natural range 0 to 1000 := 0; signal c1, c2 : boolean;
begin
  dut: entity work.driver22 port map (f0 => f0, f1 => f1, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 30 loop
      f0 <= (k * 97 + 1) mod 1001; f1 <= (k * 331 + 7) mod 1001;
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
