entity lrm_integer64_tb is end entity;
architecture tb of lrm_integer64_tb is
  signal a : integer range 0 to 2**40 - 1 := 123456789012;
  signal b : integer range -2**35 to 2**35 := -9876543210;
  signal k : integer range 1 to 1000 := 37;
  signal c1, c2, c3, c4, c5 : boolean;
begin
  dut: entity work.lrm_integer64 port map (a, b, k, c1, c2, c3, c4, c5);
  process begin
    for i in 0 to 300 loop
      a <= (i * 3664883117) mod 2**40; b <= ((i * 7919 * 104729 * 31) mod 2**36) - 2**35;
      k <= (i * 13) mod 1000 + 1; wait for 1 ns;
      assert c1 and c2 and c3 and c4 and c5 report integer'image(i) severity failure;
    end loop;
    a <= 2**40 - 1; b <= -2**35; k <= 1000; wait for 1 ns;
    assert c1 and c2 and c3 and c4 and c5 severity failure;
    a <= 0; b <= 2**35; k <= 1; wait for 1 ns;
    assert c1 and c2 and c3 and c4 and c5 severity failure;
    wait;
  end process;
end architecture;
