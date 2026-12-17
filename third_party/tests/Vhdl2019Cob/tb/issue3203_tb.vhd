library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue3203_tb is end entity;
architecture tb of issue3203_tb is
  signal valid, r0, r1, r2 : std_logic := '0'; signal data : std_logic_vector(7 downto 0) := x"00"; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue3203 port map (valid, data, r0, r1, r2, c1, c2, c3);
  process begin
    for k in 0 to 40 loop
      valid <= '1' when k mod 3 = 0 else '0';
      r0 <= '1' when k mod 2 = 0 else '0'; r1 <= '1' when k mod 4 < 2 else '0'; r2 <= '1' when k mod 5 /= 0 else '0';
      data <= std_logic_vector(to_unsigned((k * 37) mod 256, 8));
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
