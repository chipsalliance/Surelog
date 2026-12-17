use work.pack.all;
entity view4_tb is end entity;
architecture tb of view4_tb is
  signal ix, oy : natural range 0 to 1023;
  signal ip, iq : bit_vector(1 to 3);
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.view4 port map (ix => ix, oy => oy, ip => ip, iq => iq, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 40 loop
      ix <= (k * 37) mod 1024; oy <= (k * 91 + 5) mod 1024;
      case k mod 4 is when 0 => ip <= "000"; iq <= "111"; when 1 => ip <= "110"; iq <= "010"; when 2 => ip <= "011"; iq <= "100"; when others => ip <= "101"; iq <= "001"; end case;
      if k = 3 then ix <= 7; oy <= 12; end if;
      wait for 1 ns;
      assert c1 and c2 and c3 and c4 report "check failed at " & integer'image(k) severity failure;
    end loop;
    wait;
  end process;
end architecture;
