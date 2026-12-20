library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity lrm_record_conv_port_tb is end entity;
architecture tb of lrm_record_conv_port_tb is
  signal d : std_logic_vector(7 downto 0) := x"2A"; signal k : natural range 0 to 100 := 5;
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.lrm_record_conv_port port map (d, k, c1, c2, c3);
  process begin
    for i in 0 to 255 loop
      for j in 0 to 10 loop
        d <= std_logic_vector(to_unsigned(i, 8)); k <= j * 10; wait for 1 ns;
        assert c1 and c2 and c3 report integer'image(i) & " " & integer'image(j) severity failure;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
