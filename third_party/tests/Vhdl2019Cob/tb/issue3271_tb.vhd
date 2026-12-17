library ieee; use ieee.std_logic_1164.all;
entity issue3271_tb is end entity;
architecture tb of issue3271_tb is
  signal v, r : std_logic; signal c1, c2 : boolean;
begin
  dut: entity work.issue3271 port map (valid => v, rdy_in => r, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 3 loop
      v <= '1' when k mod 2 = 1 else '0'; r <= '1' when k / 2 = 1 else '0';
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
