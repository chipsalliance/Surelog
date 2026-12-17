-- Oracle of sv_top_vhdl_generic_type: top.sv written in VHDL, run under
-- nvc.
-- nvc: sel_ent.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
entity sv_top_vhdl_generic_type_golden is
  port (a, b : in std_logic_vector(11 downto 0) := x"000";
        c, d : in std_logic_vector(3 downto 0) := x"0";
        sel : in std_logic := '0';
        y : out std_logic_vector(11 downto 0);
        z : out std_logic_vector(3 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_generic_type_golden is
  subtype v12 is std_logic_vector(11 downto 0);
  subtype v4 is std_logic_vector(3 downto 0);
  signal y_s : v12;
  signal z_s : v4;
begin
  u12 : entity work.sel_ent generic map (t => v12) port map (a => a, b => b, sel => sel, y => y_s);
  u4 : entity work.sel_ent generic map (t => v4) port map (a => c, b => d, sel => sel, y => z_s);
  y <= y_s; z <= z_s;
  check_1 <= (y_s = b and z_s = d) when sel = '1' else (y_s = a and z_s = c);
end architecture;
