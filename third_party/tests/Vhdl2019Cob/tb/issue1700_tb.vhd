use std.env.all;
entity issue1700_tb is end entity;
architecture tb of issue1700_tb is
  signal a, b, c, d, c1, c2 : boolean := false;
begin
  dut: entity work.issue1700 port map (a => a, b => b, c => c, d => d, check_1 => c1, check_2 => c2);
  process begin
    for k in 0 to 15 loop
      a <= k mod 2 = 1; b <= (k / 2) mod 2 = 1; c <= (k / 4) mod 2 = 1; d <= (k / 8) mod 2 = 1;
      wait for 1 ns;
      assert c1 and c2 report integer'image(k) severity failure;
    end loop;
    assert GetVhdlAssertCount(error) = 0 severity failure;
    wait;
  end process;
end architecture;
