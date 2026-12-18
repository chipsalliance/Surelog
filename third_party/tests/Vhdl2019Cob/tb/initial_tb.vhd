entity initial_tb is end entity;
architecture tb of initial_tb is
  signal a : integer range -100 to 100 := 0; signal s : integer; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.initial port map (a, s, c1, c2, c3, c4);
  process begin
    for i in -10 to 10 loop
      a <= i * 9;
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
