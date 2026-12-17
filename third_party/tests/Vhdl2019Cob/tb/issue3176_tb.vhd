library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue3176_tb is end entity;
architecture tb of issue3176_tb is
  signal din : std_logic_vector(7 downto 0); signal rin : std_logic; signal c1, c2 : boolean;
begin
  dut: entity work.issue3176 port map (din => din, rin => rin, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 40 loop
      din <= std_logic_vector(to_unsigned((k * 37) mod 256, 8)); rin <= '1' when k mod 3 = 1 else '0';
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
