library ieee; use ieee.numeric_bit.all;
entity lrm_private_eq_generic_tb is end entity;
architecture tb of lrm_private_eq_generic_tb is
  signal a : integer range 0 to 15 := 3; signal b : integer range 0 to 15 := 9;
  signal t : bit_vector(0 to 3) := "0110";
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_private_eq_generic port map (a, b, t, c1, c2, c3, c4);
  process begin
    for i in 0 to 15 loop
      for j in 0 to 15 loop
        for k in 0 to 15 loop
          a <= i; b <= j; t <= bit_vector(to_unsigned(k, 4)); wait for 1 ns;
          assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
        end loop;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
