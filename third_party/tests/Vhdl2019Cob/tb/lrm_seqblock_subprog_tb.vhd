entity lrm_seqblock_subprog_tb is end entity;
architecture tb of lrm_seqblock_subprog_tb is
  signal x : integer range -50 to 50 := 4; signal n : natural range 0 to 6 := 3;
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_seqblock_subprog port map (x, n, c1, c2, c3);
  process begin
    for i in -50 to 50 loop
      x <= i; n <= (i + 50) mod 7;
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
