library ieee; use ieee.numeric_bit.all;
entity vhdl2019_tb is end entity;
architecture tb of vhdl2019_tb is
  signal a, b, c, z1, z2 : bit_vector(3 downto 0) := "0000"; signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.vhdl2019 port map (a, b, c, z1, z2, c1, c2, c3, c4);
  process begin
    for i in 0 to 15 loop
      for j in 0 to 15 loop
        a <= bit_vector(to_unsigned(i, 4)); b <= bit_vector(to_unsigned(j, 4));
        c <= bit_vector(to_unsigned((i * 5 + j * 3) mod 16, 4));
        wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
