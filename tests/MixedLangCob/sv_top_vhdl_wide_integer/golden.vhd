-- Oracle of sv_top_vhdl_wide_integer: top.sv written in VHDL, run under
-- nvc.
-- nvc: wide.vhd golden.vhd
entity sv_top_vhdl_wide_integer_golden is
  generic (G1 : integer := 2**37);
  port (x : in integer range 0 to 2**40 - 1 := 0;
        s0_o : out integer;
        check_1, check_2, check_3 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_wide_integer_golden is
  signal s0, s1 : integer;
  signal h0, h1 : integer range 0 to 255;
begin
  u0 : entity work.wide port map (x => x, s => s0, hi => h0);
  u1 : entity work.wide generic map (G => G1) port map (x => x, s => s1, hi => h1);
  s0_o <= s0;
  check_1 <= s0 = x + 2**36;
  check_2 <= s1 = x + G1;
  check_3 <= h0 = x / 2**32 and h1 = h0;
end architecture;
