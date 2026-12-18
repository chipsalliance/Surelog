entity issue760_tb is end entity;
architecture tb of issue760_tb is
  signal a, b, c : integer range -100 to 100 := 0; signal m : integer; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue760 port map (a, b, c, m, c1, c2, c3);
  process begin
    for i in -3 to 3 loop
      for j in -3 to 3 loop
        for k in -2 to 2 loop
          a <= i * 31; b <= j * 29 + 1; c <= k * 47 - 3;
          wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
        end loop;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
