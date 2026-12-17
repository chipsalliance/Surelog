entity func24_tb is end entity;
architecture tb of func24_tb is
  signal n : natural range 0 to 255; signal c1, c2 : boolean;
begin
  dut: entity work.func24 port map (n => n, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 255 loop n <= k; wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
