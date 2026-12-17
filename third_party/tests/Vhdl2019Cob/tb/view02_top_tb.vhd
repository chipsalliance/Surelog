library ieee; use ieee.std_logic_1164.all;
entity view02_top_tb is end entity;
architecture tb of view02_top_tb is
  signal c, a, b : std_logic; signal c1, c2 : boolean;
begin
  dut: entity work.view02_top port map (ctrl => c, a => a, b => b, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 7 loop
      c <= '1' when k mod 2 = 1 else '0'; a <= '1' when (k / 2) mod 2 = 1 else '0'; b <= '1' when k / 4 = 1 else '0';
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
