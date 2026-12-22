library ieee; use ieee.numeric_bit.all;
entity lrm_cond_return_tb is end entity;
architecture tb of lrm_cond_return_tb is
  signal a : natural range 0 to 255 := 37; signal b : natural range 0 to 255 := 200;
  signal v : bit_vector(7 downto 0) := x"28";
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_cond_return port map (a, b, v, c1, c2, c3, c4);
  process begin
    for i in 0 to 255 loop
      for j in 0 to 31 loop
        a <= i; b <= (j * 9) mod 256; v <= bit_vector(to_unsigned((i * 7 + j) mod 256, 8)); wait for 1 ns;
        assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
