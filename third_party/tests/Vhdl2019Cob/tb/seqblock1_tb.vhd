entity seqblock1_tb is end entity;
architecture tb of seqblock1_tb is
  signal n : natural range 1 to 100 := 1; signal c1, c2 : boolean;
begin
  dut: entity work.seqblock1 port map (n => n, check_1 => c1, check_2 => c2);
  process begin
    for k in 1 to 100 loop n <= k; wait for 1 ns; assert c1 and c2 severity failure; end loop; wait;
  end process;
end architecture;
