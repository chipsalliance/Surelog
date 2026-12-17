entity lcs2016_19_tb is end entity;
architecture tb of lcs2016_19_tb is
  signal a : integer range -100 to 100 := 0; signal i : natural range 0 to 2 := 0; signal y : integer;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lcs2016_19 port map (a, i, y, c1, c2, c3, c4);
  process begin
    for k in 0 to 40 loop
      a <= (k * 53) mod 201 - 100; i <= k mod 3;
      wait for 1 ns; assert c1 and c2 and c3 and c4 and y = -a report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
