entity lrm_seqblock_generate_tb is end entity;
architecture tb of lrm_seqblock_generate_tb is
  signal a : integer range 0 to 255 := 40; signal op : integer range 0 to 3 := 2;
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_seqblock_generate port map (a, op, c1, c2, c3);
  process begin
    for i in 0 to 255 loop
      for j in 0 to 3 loop
        a <= i; op <= j; wait for 1 ns;
        assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
