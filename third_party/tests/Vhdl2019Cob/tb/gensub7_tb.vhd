library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity gensub7_tb is end entity;
architecture tb of gensub7_tb is
  signal a : unsigned(3 downto 0) := "0000"; signal i : integer range -1000 to 1000 := 0;
  signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.gensub7 port map (a => a, i => i, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4, check_5 => c5);
  process begin
    for k in 0 to 15 loop
      a <= to_unsigned(k, 4); i <= k * 61 - 500;
      wait for 1 ns; assert c1 and c2 and c3 and c4 and c5 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
