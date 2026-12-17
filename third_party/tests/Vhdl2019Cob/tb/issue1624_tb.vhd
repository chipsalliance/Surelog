library ieee; use ieee.numeric_std.all;
entity issue1624_tb is end entity;
architecture tb of issue1624_tb is
  signal d0, d1, d2 : signed(31 downto 0); signal c1, c2 : boolean;
begin
  dut: entity work.issue1624 port map (d0 => d0, d1 => d1, d2 => d2, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 15 loop d0 <= to_signed(k * 300000000 - 2000000000, 32); d1 <= to_signed(2000000000 - k * 270000000, 32); d2 <= to_signed((k mod 3 - 1) * 5, 32); wait for 1 ns;
      assert c1 and c2 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
