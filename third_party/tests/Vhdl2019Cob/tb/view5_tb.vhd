use work.pack.all;
entity view5_tb is end entity;
architecture tb of view5_tb is
  signal ix, oy : natural range 0 to 1023;
  signal c1, c2, c3 : boolean;
begin
  dut: entity work.view5 port map (ix => ix, oy => oy, check_1 => c1, check_2 => c2, check_3 => c3);
  process begin
    for k in 0 to 40 loop
      ix <= (k * 37) mod 1024; oy <= (k * 91 + 5) mod 1024;
      if k = 3 then ix <= 7; oy <= 12; end if;
      wait for 1 ns;
      assert c1 and c2 and c3 report "check failed at " & integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
