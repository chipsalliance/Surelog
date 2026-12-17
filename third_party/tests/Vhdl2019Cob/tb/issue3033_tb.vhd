entity issue3033_tb is end entity;
architecture tb of issue3033_tb is
  signal s : bit_vector(7 downto 0); signal f : bit; signal n : integer range -1000 to 1000;
  signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.issue3033 port map (s => s, f => f, n => n, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4, check_5 => c5);
  process begin
    for k in 0 to 255 loop
      for b in 0 to 1 loop
        for j in 0 to 1 loop
          s <= bit_vector'(x"00") when k = 0 else bit_vector'(x"ff") when k = 255 else
               bit_vector'(x"5a") when k mod 3 = 0 else bit_vector'(x"01") when k mod 3 = 1 else bit_vector'(x"80");
          f <= '1' when b = 1 else '0';
          n <= (k * 7 - 900) * (1 - 2 * j);
          wait for 1 ns;
          assert c1 and c2 and c3 and c4 and c5 report integer'image(k) & to_string(c1) & to_string(c2) & to_string(c3) & to_string(c4) & to_string(c5) severity failure;
        end loop;
      end loop;
    end loop; wait;
  end process;
end architecture;
