library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity view03_top_tb is end entity;
architecture tb of view03_top_tb is
  signal clk, rst, rv, tr : std_logic := '0';
  signal rd : std_logic_vector(7 downto 0);
  signal c1, c2 : boolean;
begin
  dut: entity work.view03_top port map (clk => clk, rst => rst, rx_valid => rv, rx_data => rd, tx_ready => tr, check_1 => c1, check_2 => c2);
  process begin
    rst <= '1';
    for k in 0 to 60 loop
      rv <= '1' when (k * 7) mod 3 /= 0 else '0';
      tr <= '1' when (k * 5) mod 4 /= 1 else '0';
      rd <= std_logic_vector(to_unsigned((k * 37) mod 256, 8));
      if k = 2 then rst <= '0'; end if;
      if k = 40 then rst <= '1'; end if;
      if k = 42 then rst <= '0'; end if;
      wait for 1 ns; clk <= '1'; wait for 1 ns; clk <= '0'; wait for 1 ns;
      assert c1 and c2 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
