entity lrm_object_attrs_tb is end entity;
architecture tb of lrm_object_attrs_tb is
  signal x : integer range 3 to 12 := 5; signal k : integer range 1 to 2 := 1;
  signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.lrm_object_attrs port map (x, k, c1, c2, c3, c4, c5);
  process begin
    for i in 3 to 12 loop
      for j in 1 to 2 loop
        x <= i; k <= j;
        wait for 1 ns; assert c1 and c2 and c3 and c4 and c5 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
