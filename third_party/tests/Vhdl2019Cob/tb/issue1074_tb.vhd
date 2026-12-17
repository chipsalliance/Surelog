use work.test_pkg.all;
entity issue1074_tb is end entity;
architecture tb of issue1074_tb is
  signal d : test_record; signal c1 : boolean;
begin
  dut: entity work.issue1074 port map (d => d, check_1 => c1);
  process begin
    for k in 0 to 3 loop
      case k is when 0 => d <= ('1', '0'); when 1 => d <= ('0', '1'); when 2 => d <= ('1', '1'); when others => d <= ('0', '0'); end case;
      wait for 1 ns; assert c1 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
