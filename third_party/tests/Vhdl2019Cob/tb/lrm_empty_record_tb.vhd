entity lrm_empty_record_tb is end entity;
architecture tb of lrm_empty_record_tb is
  signal t : natural range 0 to 15 := 4; signal v : integer range -127 to 127 := -9;
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_empty_record port map (t, v, c1, c2, c3);
  process begin
    for i in 0 to 15 loop
      for j in -127 to 127 loop
        t <= i; v <= j; wait for 1 ns;
        assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
