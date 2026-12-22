library ieee; use ieee.numeric_bit.all;
entity lrm_view_procedure_param_tb is end entity;
architecture tb of lrm_view_procedure_param_tb is
  signal a : integer range 0 to 255 := 77; signal b : integer range 0 to 255 := 140;
  signal n : bit_vector(0 to 3) := "0110";
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_view_procedure_param port map (a, b, n, c1, c2, c3, c4);
  process begin
    for i in 0 to 255 loop
      for j in 0 to 15 loop
        a <= i; b <= (i * 7 + j * 29) mod 256; n <= bit_vector(to_unsigned(j, 4)); wait for 1 ns;
        assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
