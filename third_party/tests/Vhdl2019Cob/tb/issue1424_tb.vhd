entity issue1424_tb is end entity;
architecture tb of issue1424_tb is
  signal i : natural range 1 to 19 := 1; signal c : character;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue1424 port map (i, c, c1, c2, c3, c4);
  process begin
    for k in 1 to 19 loop
      i <= k;
      wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
