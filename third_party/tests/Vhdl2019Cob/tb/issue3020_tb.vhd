library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue3020_tb is end entity;
architecture tb of issue3020_tb is
  signal e : std_logic := '0'; signal v, w : std_logic_vector(3 downto 0) := x"0"; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue3020 port map (e => e, v => v, w => w, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 63 loop
      e <= '1' when k mod 2 = 1 else '0'; v <= std_logic_vector(to_unsigned(k / 4, 4)); w <= std_logic_vector(to_unsigned((k * 5) mod 16, 4));
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
