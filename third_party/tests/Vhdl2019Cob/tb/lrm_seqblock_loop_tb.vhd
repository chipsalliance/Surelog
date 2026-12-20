entity lrm_seqblock_loop_tb is end entity;
architecture tb of lrm_seqblock_loop_tb is
  signal a : integer range 0 to 100 := 6; signal b : integer range 0 to 100 := 3;
  signal sel : boolean := true; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_seqblock_loop port map (a, b, sel, c1, c2, c3, c4);
  process begin
    for i in 0 to 100 loop
      for j in 0 to 20 loop
        a <= i; b <= (j * 5) mod 101; sel <= (i + j) mod 2 = 0; wait for 1 ns;
        assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
