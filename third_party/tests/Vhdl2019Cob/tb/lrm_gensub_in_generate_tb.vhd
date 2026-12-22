entity lrm_gensub_in_generate_tb is end entity;
architecture tb of lrm_gensub_in_generate_tb is
  signal a : integer range 0 to 255 := 9; signal b : integer range 0 to 255 := 31;
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_gensub_in_generate port map (a, b, c1, c2, c3);
  process begin
    for i in 0 to 255 loop
      for j in 0 to 15 loop
        a <= i; b <= (i * 3 + j * 17) mod 256; wait for 1 ns;
        assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
