library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity genpack17_tb is end entity;
architecture tb of genpack17_tb is
  signal xi : integer range -1000 to 1000 := 0; signal xu : unsigned(7 downto 0) := (others => '0');
  signal c1, c2 : boolean;
begin
  dut: configuration work.genpack17 port map (xi => xi, xu => xu, check_1 => c1, check_2 => c2);
  process begin
    for k in -20 to 20 loop
      xi <= k * 47; xu <= to_unsigned((k * 37) mod 256, 8);
      wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
