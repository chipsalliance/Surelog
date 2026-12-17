entity signal32_tb is end entity;
architecture tb of signal32_tb is
  signal d, x1 : integer range 0 to 1023; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.signal32 port map (d => d, x1 => x1, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 30 loop d <= (k*37) mod 1024; x1 <= (k*91) mod 1024; wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
