entity lrm_physical_generic_tb is end entity;
architecture tb of lrm_physical_generic_tb is
  signal k : natural range 0 to 255 := 3; signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_physical_generic port map (k, c1, c2, c3);
  process begin
    for i in 0 to 255 loop
      k <= i; wait for 1 ns;
      assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
