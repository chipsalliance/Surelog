entity cond5_tb is end entity;
architecture tb of cond5_tb is
  signal sel : natural range 0 to 3; signal v : integer range -100 to 100; signal c1, c3 : boolean;
begin
  dut: entity work.cond5 port map (sel => sel, v => v, check_1 => c1, check_3 => c3);
  process begin
    for n in 0 to 31 loop sel <= n mod 4; v <= n * 6 - 93; wait for 1 ns;
      assert c1 and c3 report integer'image(n) severity failure; end loop; wait;
  end process;
end architecture;
