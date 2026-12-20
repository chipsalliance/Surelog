entity lrm_parameter_keyword_tb is end entity;
architecture tb of lrm_parameter_keyword_tb is
  signal x : integer range -20 to 20 := 3; signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_parameter_keyword port map (x, c1, c2, c3);
  process begin
    for i in -20 to 20 loop
      x <= i; wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
