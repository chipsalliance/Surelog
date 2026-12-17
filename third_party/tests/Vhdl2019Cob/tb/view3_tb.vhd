use work.pack.all;
entity view3_tb is end entity;
architecture tb of view3_tb is
  signal ix, oy : natural range 0 to 1023;
  signal ib : bit_vector(1 to 3);
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.view3 port map (ix => ix, oy => oy, ib => ib, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 40 loop
      ix <= (k * 37) mod 1024; oy <= (k * 91 + 5) mod 1024;
      case k mod 4 is when 0 => ib <= "000"; when 1 => ib <= "110"; when 2 => ib <= "011"; when others => ib <= "101"; end case;
      if k = 3 then ix <= 7; oy <= 12; ib <= "101"; end if;
      wait for 1 ns;
      assert c1 and c2 and c3 and c4 report "check failed at " & integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
