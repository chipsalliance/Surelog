library ieee; use ieee.std_logic_1164.all;
entity open1_tb is end entity;
architecture tb of open1_tb is
  signal xa : std_logic_vector(1 downto 0); signal c1, c2 : boolean;
  type v_t is array (0 to 3) of std_logic_vector(1 downto 0);
  constant vs : v_t := ("00", "01", "10", "11");
begin
  dut: entity work.open1 port map (xa => xa, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 3 loop xa <= vs(k); wait for 1 ns; assert c1 and c2 report integer'image(k) severity failure; end loop; wait;
  end process;
end architecture;
