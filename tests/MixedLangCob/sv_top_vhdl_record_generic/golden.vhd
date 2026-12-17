-- Oracle of sv_top_vhdl_record_generic: top.sv written in VHDL, run
-- under nvc.
-- nvc: xform.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use work.cfg_pkg.all;
entity sv_top_vhdl_record_generic_golden is
  port (a : in std_logic_vector(7 downto 0) := x"00";
        y1, y2, y3 : out std_logic_vector(7 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_record_generic_golden is
  signal s1, s2, s3 : std_logic_vector(7 downto 0);
begin
  u1 : entity work.xform generic map (CFG => (sh => 3, inv => true)) port map (a => a, y => s1);
  u2 : entity work.xform generic map (CFG => (sh => 5, inv => false)) port map (a => a, y => s2);
  u3 : entity work.xform port map (a => a, y => s3);
  y1 <= s1; y2 <= s2; y3 <= s3;
  check_1 <= s1 = not (a(4 downto 0) & a(7 downto 5)) and s2 = (a(2 downto 0) & a(7 downto 3)) and s3 = a;
end architecture;
