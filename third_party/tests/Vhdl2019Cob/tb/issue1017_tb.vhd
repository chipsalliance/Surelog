entity issue1017_tb is end entity;
architecture tb of issue1017_tb is
  signal di : integer_vector(0 to 3) := (0, 0, 0, 0); signal db : bit_vector(0 to 3) := "0000"; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue1017 port map (di, db, c1, c2, c3, c4);
  process begin
    for k in 0 to 40 loop
      di <= (k, -3 * k, k * k, 1000 - k);
      for j in 0 to 3 loop db(j) <= bit'val(((k * 5) / 2 ** j) mod 2); end loop;
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
