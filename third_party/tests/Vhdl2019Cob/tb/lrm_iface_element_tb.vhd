library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity lrm_iface_element_tb is end entity;
architecture tb of lrm_iface_element_tb is
  signal a : bit_vector(7 downto 0) := "10100101"; signal i : natural range 0 to 7 := 2;
  signal s : std_logic_vector(3 downto 0) := "0110"; signal n : integer range 0 to 15 := 4;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.lrm_iface_element port map (a, i, s, n, c1, c2, c3, c4);
  process begin
    for p in 0 to 15 loop
      for q in 0 to 7 loop
        a <= bit_vector(ieee.numeric_bit.to_unsigned(p * 13 + q * 7, 8)); i <= q;
        s <= std_logic_vector(to_unsigned(p, 4)); n <= (p + q) mod 16;
        wait for 1 ns; assert c1 and c2 and c3 and c4 report integer'image(p) & " " & integer'image(q) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
