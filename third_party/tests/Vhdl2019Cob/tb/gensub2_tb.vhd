library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity gensub2_tb is end entity;
architecture tb of gensub2_tb is
  signal s : integer range -1000 to 1000 := 0; signal u : unsigned(7 downto 0) := (others => '0');
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.gensub2 port map (s => s, u => u, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in -20 to 20 loop
      s <= k * 47; u <= to_unsigned((k * 37) mod 256, 8);
      wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop;
    s <= 1000; u <= x"ff"; wait for 1 ns; assert c1 and c2 and c3 and c4 report "max" severity failure;
    wait;
  end process;
end architecture;
