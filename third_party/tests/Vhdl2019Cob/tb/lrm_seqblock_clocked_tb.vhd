entity lrm_seqblock_clocked_tb is end entity;
architecture tb of lrm_seqblock_clocked_tb is
  signal clk : bit := '0';
  signal a : integer range 0 to 255 := 12; signal b : integer range 0 to 255 := 5;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_seqblock_clocked port map (clk, a, b, c1, c2, c3, c4);
  process begin
    for i in 0 to 600 loop
      a <= (i * 37) mod 256; b <= (i * 11 + 3) mod 256; wait for 1 ns;
      clk <= '1'; wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
      clk <= '0'; wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
