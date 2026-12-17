library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity issue932_tb is end entity;
architecture tb of issue932_tb is
  signal arr : std_logic_vector(31 downto 0); signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue932 port map (arr => arr, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 40 loop arr <= std_logic_vector(to_unsigned(k * 104729 + k * k * 7919, 32)); wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
