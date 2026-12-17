library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity seqblock2_tb is end entity;
architecture tb of seqblock2_tb is
  signal d : std_logic_vector(1 to 3); signal c1, c2 : boolean;
begin
  dut: entity work.seqblock2 port map (d => d, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 7 loop d <= std_logic_vector(to_unsigned(k, 3)); wait for 1 ns;
      assert c1 and c2 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
