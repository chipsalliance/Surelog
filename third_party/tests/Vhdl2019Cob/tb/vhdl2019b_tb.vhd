entity vhdl2019b_tb is end entity;
architecture tb of vhdl2019b_tb is
  signal a, b : integer range -8 to 15 := 0; signal y : integer;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.vhdl2019b port map (a, b, y, c1, c2, c3, c4);
  process begin
    for i in -8 to 15 loop for j in -8 to 15 loop
      a <= i; b <= j;
      wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(i) & integer'image(j) severity failure;
    end loop; end loop;
    wait;
  end process;
end architecture;
