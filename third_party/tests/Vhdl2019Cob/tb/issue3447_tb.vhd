entity issue3447_tb is end entity;
architecture tb of issue3447_tb is
  signal n : natural range 0 to 7 := 0; signal x : bit := '0'; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue3447 port map (n, x, c1, c2, c3, c4);
  process begin
    for k in 0 to 15 loop
      n <= k mod 8; x <= bit'val(k / 8);
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
