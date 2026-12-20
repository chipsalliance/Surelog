-- Oracle of sv_top_vhdl_boolean_vector: top.sv written in VHDL, run under
-- nvc.
-- nvc: bvec.vhd golden.vhd
entity sv_top_vhdl_boolean_vector_golden is
  port (x, y : in boolean_vector(0 to 3) := (others => false);
        any_o : out boolean;
        check_1, check_2, check_3 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_boolean_vector_golden is
  signal z, r : boolean_vector(0 to 3);
  signal any : boolean;
begin
  u : entity work.bvec port map (x => x, y => y, z => z, r => r, any => any);
  any_o <= any;
  check_1 <= z = (x and y);
  check_2 <= r(0) = x(3) and r(1) = x(2) and r(2) = x(1) and r(3) = x(0);
  check_3 <= any = (x(0) or x(1) or x(2) or x(3));
end architecture;
