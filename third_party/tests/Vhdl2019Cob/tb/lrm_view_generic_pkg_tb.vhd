library ieee; use ieee.numeric_bit.all;
entity lrm_view_generic_pkg_tb is end entity;
architecture tb of lrm_view_generic_pkg_tb is
  signal d : bit_vector(11 downto 0) := x"A53"; signal v : bit := '1';
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_view_generic_pkg port map (d, v, c1, c2, c3);
  process begin
    for i in 0 to 511 loop
      d <= bit_vector(to_unsigned((i * 997) mod 4096, 12)); v <= '1' when i mod 3 = 0 else '0'; wait for 1 ns;
      assert c1 and c2 and c3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
