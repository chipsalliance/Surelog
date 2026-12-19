entity vhdl7_tb is end entity;
architecture tb of vhdl7_tb is
  signal a : integer range -100 to 100 := 0; signal b : integer range 0 to 50 := 0;
  signal r1, r2 : integer; signal c1, c2, c3 : boolean;
begin
  dut: entity work.vhdl7 port map (a, b, r1, r2, c1, c2, c3);
  process begin
    for i in -100 to 100 loop
      a <= i; b <= abs(i) mod 51;
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
