entity lrm_array_discrete_index_tb is end entity;
architecture tb of lrm_array_discrete_index_tb is
  signal a : integer range -100 to 100 := 7; signal b : integer range -100 to 100 := -3;
  signal c : integer range -100 to 100 := 50;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_array_discrete_index port map (a, b, c, c1, c2, c3, c4);
  process begin
    for i in -100 to 100 loop
      for j in 0 to 20 loop
        a <= i; b <= (j * 10) - 100; c <= ((i * 3 + j * 17) mod 201) - 100; wait for 1 ns;
        assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
