entity interface_tb is end entity;
architecture tb of interface_tb is
  signal n : natural range 0 to 255 := 0; signal c : bit_vector(7 downto 0); signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.interface port map (n, c, c1, c2, c3, c4);
  process begin
    for i in 0 to 255 loop
      n <= i;
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
