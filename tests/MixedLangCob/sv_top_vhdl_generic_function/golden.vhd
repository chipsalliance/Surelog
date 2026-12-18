-- Oracle of sv_top_vhdl_generic_function: top.sv written in VHDL, run
-- under nvc.  u8 maps N to its default 8: nvc 1.23.1 crashes on an
-- instance of an entity with a generic subprogram and no generic map.
-- nvc: xform.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;

entity sv_top_vhdl_generic_function_golden is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        y8 : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_generic_function_golden is
  signal y8_i : std_logic_vector(7 downto 0);
  signal y4 : std_logic_vector(3 downto 0);
  signal y3 : std_logic_vector(2 downto 0);
begin
  u8 : entity work.xform generic map (N => 8) port map (a => x, y => y8_i);
  u4 : entity work.xform generic map (N => 4) port map (a => x(7 downto 4), y => y4);
  u3 : entity work.xform generic map (N => 3) port map (a => x(2 downto 0), y => y3);
  y8 <= y8_i;
  check_1 <= y8_i = x(0) & x(1) & x(2) & x(3) & x(4) & x(5) & x(6) & x(7);
  check_2 <= y4 = x(4) & x(5) & x(6) & x(7);
  check_3 <= y3 = x(0) & x(1) & x(2);
end architecture;
