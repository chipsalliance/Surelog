entity view7_tb is end entity;
architecture tb of view7_tb is
  signal x, b : natural range 0 to 1023;
  signal c1, c2 : boolean;
begin
  dut: entity work.view7 port map (b_i => b, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 40 loop
      b <= (k * 91 + 5) mod 1024;
      wait for 1 ns;
      assert c1 and c2 report "check failed at " & integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
