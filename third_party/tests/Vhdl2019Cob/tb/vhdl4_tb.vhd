entity vhdl4_tb is end entity;
architecture tb of vhdl4_tb is
  signal s : natural range 0 to 3 := 0; signal n : integer range 0 to 15 := 0;
  signal y : bit_vector(3 downto 0); signal c1, c2, c3, c4, c5, c6 : boolean;
begin
  dut: entity work.vhdl4 port map (s, n, y, c1, c2, c3, c4, c5, c6);
  process begin
    for i in 0 to 3 loop for j in 0 to 15 loop
      s <= i; n <= j;
      wait for 1 ns; assert c1 and c2 and c3 and c4 and c5 and c6 report integer'image(i) & integer'image(j) severity failure;
    end loop; end loop;
    wait;
  end process;
end architecture;
