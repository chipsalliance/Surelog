use work.lrm_gentype_prior_element_pkg.all;
entity lrm_gentype_prior_element_tb is end entity;
architecture tb of lrm_gentype_prior_element_tb is
  signal c0, c1, c2, c3 : colour_t := red; signal s0, s1, s2, s3 : small_t := 3;
  signal k1, k2, k3 : boolean;
begin
  dut: entity work.lrm_gentype_prior_element port map (c0, c1, c2, c3, s0, s1, s2, s3, k1, k2, k3);
  process begin
    for i in 0 to 624 loop
      c0 <= colour_t'val(i mod 5); c1 <= colour_t'val((i / 5) mod 5);
      c2 <= colour_t'val((i / 25) mod 5); c3 <= colour_t'val((i / 125) mod 5);
      s0 <= i mod 16; s1 <= (i * 7) mod 16; s2 <= (i * 3 + 5) mod 16; s3 <= (i / 16) mod 16;
      wait for 1 ns;
      assert k1 and k2 and k3 report integer'image(i) severity failure;
    end loop;
    wait;
  end process;
end architecture;
