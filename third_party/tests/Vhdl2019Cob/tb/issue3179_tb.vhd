library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue3179_tb is end entity;
architecture tb of issue3179_tb is
  signal clk, rst, v, rdy : std_logic := '0'; signal d : std_logic_vector(23 downto 0) := (others => '0'); signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue3179 port map (clk, rst, v, d, rdy, c1, c2, c3);
  process begin
    for i in 0 to 63 loop
      v <= '1' when i mod 2 = 1 else '0';
      d <= std_logic_vector(to_unsigned(i * 262139 mod 16777216, 24));
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
