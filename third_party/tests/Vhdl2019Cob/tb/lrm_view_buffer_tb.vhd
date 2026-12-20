entity lrm_view_buffer_tb is end entity;
architecture tb of lrm_view_buffer_tb is
  signal x : integer range 0 to 15 := 9; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_view_buffer port map (x, c1, c2, c3, c4);
  process begin
    for i in 0 to 15 loop
      x <= i; wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
