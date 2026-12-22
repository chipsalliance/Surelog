entity lrm_integer64_generic_tb is end entity;
architecture tb of lrm_integer64_generic_tb is
  signal a : integer range 0 to 1000 := 5;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_integer64_generic port map (a, c1, c2, c3, c4);
  process begin
    for i in 0 to 1000 loop
      a <= i; wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
