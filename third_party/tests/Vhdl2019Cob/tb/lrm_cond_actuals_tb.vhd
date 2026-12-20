library ieee; use ieee.numeric_bit.all;
entity lrm_cond_actuals_tb is end entity;
architecture tb of lrm_cond_actuals_tb is
  signal a : integer range -20 to 20 := 3; signal b : integer range -20 to 20 := -5;
  signal p : bit_vector(3 downto 0) := "0011"; signal sel : boolean := true;
  signal m : integer range 0 to 2 := 1; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_cond_actuals port map (a, b, p, sel, m, c1, c2, c3, c4);
  process begin
    for i in -20 to 20 loop
      for j in 0 to 5 loop
        a <= i; b <= (i * 7 + j * 3) mod 41 - 20; p <= bit_vector(to_unsigned((i + 20 + j) mod 16, 4));
        sel <= j mod 2 = 0; m <= j mod 3;
        wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
