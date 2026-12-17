-- Oracle of sv_top_vhdl_case_generate: top.sv written in VHDL, run under
-- nvc.
-- nvc: sel_ent.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_case_generate_golden is
  port (a, b : in std_logic_vector(7 downto 0) := x"00";
        y0, y1, y2, y3 : out std_logic_vector(7 downto 0);
        check_1 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_case_generate_golden is
  signal r0, r1, r2, r3, s : std_logic_vector(7 downto 0);
begin
  u0 : entity work.sel_ent generic map (MODE => 0, INV => false) port map (a, b, r0);
  u1 : entity work.sel_ent generic map (MODE => 1, INV => true)  port map (a, b, r1);
  u2 : entity work.sel_ent generic map (MODE => 2, INV => false) port map (a, b, r2);
  u3 : entity work.sel_ent generic map (MODE => 7, INV => true)  port map (a, b, r3);
  y0 <= r0; y1 <= r1; y2 <= r2; y3 <= r3;
  s <= std_logic_vector(unsigned(a) + unsigned(b));
  check_1 <= r0 = s and r1 = not (a xor b) and r2 = (a and b) and r3 = not (a and b);
end architecture;
