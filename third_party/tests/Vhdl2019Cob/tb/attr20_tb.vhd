entity attr20_tb is end entity;
architecture tb of attr20_tb is
  signal x : integer range 0 to 255 := 0; signal y : integer;
  signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.attr20 port map (x, y, c1, c2, c3, c4, c5);
  process begin
    for k in 0 to 255 loop
      x <= k;
      wait for 1 ns;
      assert c1 and c2 and c3 and c4 and c5 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
