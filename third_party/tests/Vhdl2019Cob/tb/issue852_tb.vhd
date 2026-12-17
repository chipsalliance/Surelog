entity issue852_tb is end entity;
architecture tb of issue852_tb is
  signal d4, d7 : bit_vector(31 downto 0);
  signal sel : natural range 0 to 7;
  signal c1, c2, c3, c4 : boolean;
begin
  dut: entity work.issue852 port map (d4 => d4, d7 => d7, sel => sel, check_1 => c1, check_2 => c2, check_3 => c3, check_4 => c4);
  process begin
    for k in 0 to 23 loop
      d4 <= x"deadbeef" when k mod 3 = 0 else x"12345678" when k mod 3 = 1 else x"00000000";
      d7 <= x"cafebabe" when k mod 2 = 0 else x"80000001";
      sel <= k mod 8; wait for 1 ns;
      assert c1 and c2 and c3 and c4 report integer'image(k) severity failure;
    end loop; wait;
  end process;
end architecture;
