entity value3_tb is end entity;
architecture tb of value3_tb is
  signal s : bit := '0'; signal c1, c2 : boolean;
begin
  dut: entity work.value3 port map (sel => s, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 3 loop
      s <= '1' when k mod 2 = 1 else '0';
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
