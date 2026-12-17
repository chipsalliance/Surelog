-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1366.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a BLOCK port of mode view over an ARRAY of records with an
-- unconstrained element (view (s_axis_v) of axis_arr_t), associated
-- element by element (s_axis(0) => ..., s_axis(1) => ...), written inside
-- the block.  The values written come from `in` ports, and each upstream
-- assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_2 is not proven on read_uhdm's netlist:
-- s_axis(1).data'length of an unconstrained record element is not
-- evaluated (a read_uhdm defect, not Surelog's).
entity issue1366 is
  port ( d0, d1 : in bit_vector(1 downto 0) := "01";
         o0, o1 : out bit_vector(1 downto 0);
         check_1, check_2 : out boolean );
end;

architecture tb of issue1366 is
  type axis_t is record
    data : bit_vector;
  end record;
  type axis_arr_t is array (natural range <>) of axis_t;
  view s_axis_v of axis_t is
    data : out;
  end view;

  signal s_axis : axis_arr_t(0 to 1)(data(1 downto 0));
begin

  b1 : block
    port (s_axis : view (s_axis_v) of axis_arr_t);
    port map (
      s_axis(0) => s_axis(0),
      s_axis(1) => s_axis(1)
    );
  begin
      s_axis(1).data <= not d1;
      s_axis(0).data <= d0;
  end block;

  o0 <= s_axis(0).data;
  o1 <= s_axis(1).data;
  check_1 <= s_axis(1).data = not d1 and s_axis(0).data = d0;
  -- the upstream values
  check_2 <= s_axis(1).data'length = 2
             and (s_axis(1).data = "10" or d1 /= "01")
             and (s_axis(0).data = "01" or d0 /= "01");

end architecture;
