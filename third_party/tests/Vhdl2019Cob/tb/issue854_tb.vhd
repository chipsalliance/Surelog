entity issue854_tb is end entity;
architecture tb of issue854_tb is
  signal a1, f2 : natural range 0 to 1023; signal c1, c2, c3 : boolean;
begin
  dut: entity work.issue854 port map (a1 => a1, f2 => f2, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 40 loop
      a1 <= (k * 37) mod 1024; f2 <= (k * 91 + 5) mod 512;
      if k = 3 then a1 <= 1; f2 <= 5; end if;
      wait for 1 ns; assert c1 and c2 and c3 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
