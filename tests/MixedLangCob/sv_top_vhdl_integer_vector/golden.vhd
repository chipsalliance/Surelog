-- Oracle of sv_top_vhdl_integer_vector: top.sv written in VHDL, run under
-- nvc.
-- nvc: vsum.vhd golden.vhd
entity sv_top_vhdl_integer_vector_golden is
  port (a, b, c : in integer range -128 to 127 := 0;
        sum : out integer;
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_integer_vector_golden is
  signal v, r : integer_vector(0 to 2) := (others => 0);
  signal s : integer;
begin
  v(0) <= a;
  v(1) <= b;
  v(2) <= c;
  u : entity work.vsum port map (v => v, sum => s, r => r);
  sum <= s;
  check_1 <= s = a + b + c;
  check_2 <= r(0) = 2 * c and r(2) = 2 * a;
  check_3 <= r(1) = 2 * b;
end architecture;
