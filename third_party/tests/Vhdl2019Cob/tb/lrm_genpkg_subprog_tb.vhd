entity lrm_genpkg_subprog_tb is end entity;
architecture tb of lrm_genpkg_subprog_tb is
  signal a : natural range 0 to 1000 := 11; signal b : natural range 0 to 1000 := 4;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_genpkg_subprog port map (a, b, c1, c2, c3, c4);
  process begin
    for i in 0 to 40 loop
      for j in 0 to 20 loop
        a <= (i * 25) mod 1001; b <= (j * 50) mod 1001; wait for 1 ns;
        assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
