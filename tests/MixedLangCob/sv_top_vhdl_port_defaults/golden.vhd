-- Oracle of sv_top_vhdl_port_defaults: top.sv written in VHDL, run under
-- nvc.
-- nvc: def_ent.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_port_defaults_golden is
  port (a, b : in std_logic_vector(7 downto 0) := x"00";
        en   : in std_logic := '0';
        y1   : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_port_defaults_golden is
  signal y1_s, y2, y3, y4 : std_logic_vector(7 downto 0);
  function plus(x : std_logic_vector(7 downto 0); k : natural) return std_logic_vector is
  begin
    return std_logic_vector(unsigned(x) + k);
  end function;
begin
  u1 : entity work.def_ent port map (a => a, b => b, en => en, y => y1_s);
  u2 : entity work.def_ent port map (a => a, y => y2);
  u3 : entity work.def_ent generic map (OFS => 0) port map (a => a, b => open, en => en, y => y3);
  u4 : entity work.def_ent generic map (INV => true) port map (a => a, y => y4);
  y1 <= y1_s;
  check_1 <= y1_s = std_logic_vector(unsigned(a) + unsigned(b) + 3) when en = '1' else y1_s = a;
  check_2 <= y2 = plus(a, 16#13#);
  check_3 <= y3 = plus(a, 16#10#) when en = '1' else y3 = a;
  check_4 <= y4 = not plus(a, 16#13#);
end architecture;
