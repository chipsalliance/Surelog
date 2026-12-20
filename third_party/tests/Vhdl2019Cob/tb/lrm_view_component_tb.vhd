entity lrm_view_component_tb is end entity;
architecture tb of lrm_view_component_tb is
  signal x : integer range 0 to 255 := 11; signal y : integer range 0 to 255 := 40;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_view_component port map (x, y, c1, c2, c3, c4);
  process begin
    for i in 0 to 31 loop
      for j in 0 to 31 loop
        x <= (i * 41) mod 256; y <= (j * 29 + 200) mod 256; wait for 1 ns;
        assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
