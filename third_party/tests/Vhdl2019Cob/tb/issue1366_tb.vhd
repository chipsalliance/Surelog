entity issue1366_tb is end entity;
architecture tb of issue1366_tb is
  signal d0, d1 : bit_vector(1 downto 0); signal c1, c2 : boolean;
  type bv_arr is array (0 to 3) of bit_vector(1 downto 0);
  constant vals : bv_arr := ("00", "01", "10", "11");
begin
  dut: entity work.issue1366 port map (d0 => d0, d1 => d1, check_1 => c1, check_2 => c2);
  process begin
    for i in 0 to 3 loop for j in 0 to 3 loop d0 <= vals(i); d1 <= vals(j); wait for 1 ns;
      assert c1 and c2 report integer'image(i) & integer'image(j) severity failure; end loop; end loop; wait;
  end process;
end architecture;
