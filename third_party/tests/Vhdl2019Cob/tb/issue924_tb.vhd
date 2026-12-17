library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue924_tb is end entity;
architecture tb of issue924_tb is
  signal l, r : signed(15 downto 0) := (others => '0'); signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue924 port map (l => l, r => r, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in -10 to 10 loop
      l <= to_signed(k * 3001, 16); r <= to_signed(-k * 1777 + 5, 16);
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
