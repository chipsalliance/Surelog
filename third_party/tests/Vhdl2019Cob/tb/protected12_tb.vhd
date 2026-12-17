entity protected12_tb is end entity;
architecture tb of protected12_tb is
  signal clk, e1, e2 : bit := '0'; signal c1, c2, c3 : boolean;
begin
  dut: entity work.protected12 port map (clk => clk, e1 => e1, e2 => e2, check_1 => c1, check_2 => c2, check_3 => c3);
  process
    variable k : natural := 0;
  begin
    for i in 0 to 40 loop
      e1 <= '1' when (i mod 3) /= 0 else '0';
      e2 <= '1' when (i mod 2) = 0 else '0';
      wait for 1 ns; clk <= '1'; wait for 1 ns; clk <= '0';
      assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
