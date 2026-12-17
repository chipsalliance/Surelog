entity arith6_tb is end entity;
architecture tb of arith6_tb is
  signal a : natural range 0 to 1023 := 0; signal b : integer range -512 to 511 := 0; signal c1, c2, c3 : boolean;
begin
  dut: entity work.arith6 port map (a => a, b => b, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 40 loop
      a <= (k * 211) mod 1024; b <= (k * 77) mod 1024 - 512;
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
