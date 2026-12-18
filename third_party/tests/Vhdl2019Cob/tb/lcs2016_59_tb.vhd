entity lcs2016_59_tb is end entity;
architecture tb of lcs2016_59_tb is
  signal a, b : integer range -128 to 127 := 0; signal e : character := 'a'; signal lo : integer;
  signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.lcs2016_59 port map (a, b, e, lo, c1, c2, c3, c4, c5);
  process begin
    for i in -7 to 7 loop
      for j in -4 to 4 loop
        a <= i * 13; b <= j * 23; e <= character'val(97 + (i + 7) * 2 - j);
        wait for 1 ns; assert c1 and c2 and c3 and c4 and c5 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    a <= -128; b <= 127; e <= 'm'; wait for 1 ns; assert c1 and c2 and c3 and c4 and c5 severity failure;
    wait;
  end process;
end architecture;
