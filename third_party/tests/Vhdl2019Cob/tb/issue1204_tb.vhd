use work.interface.all;
entity issue1204_tb is end entity;
architecture tb of issue1204_tb is
  signal t : t_rec; signal a, b : bit_vector(7 downto 0) := x"00"; signal c1, c2 : boolean;
begin
  dut: entity work.issue1204 port map (top_port => t, a => a, b_o => b, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 40 loop
      for j in 0 to 7 loop t.x(j) <= bit'val(((k * 13) / 2 ** j) mod 2); a(j) <= bit'val(((k * 29) / 2 ** j) mod 2); end loop;
      wait for 1 ns; assert c1 and c2 and t.y = t.x rol 3 and b = a rol 2 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
