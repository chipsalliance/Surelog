entity lcs2016_18_tb is end entity;
architecture tb of lcs2016_18_tb is
  signal a : integer range -1000 to 1000 := 0; signal b : boolean := false; signal d : bit_vector(3 downto 0) := "0000";
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lcs2016_18 port map (a, b, d, c1, c2, c3, c4);
  process
    variable u : natural;
  begin
    for k in 0 to 40 loop
      a <= (k * 157) mod 2001 - 1000; b <= k mod 3 = 1;
      u := (k * 7) mod 16;
      for j in 0 to 3 loop d(j) <= bit'val((u / 2 ** j) mod 2); end loop;
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
