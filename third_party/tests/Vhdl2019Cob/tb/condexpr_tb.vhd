entity condexpr_tb is end entity;
architecture tb of condexpr_tb is
  signal x : integer range -10 to 10 := 0; signal y : integer; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.condexpr port map (x, y, c1, c2, c3, c4);
  process begin
    for k in -10 to 10 loop
      x <= k;
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
