-- Oracle of sv_top_vhdl_lib_map: top.sv written in VHDL, run under nvc.
-- nvc: --work=mylib mylib/sat.vhd --work=work wrap.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_lib_map_golden is
  port (a, b : in std_logic_vector(7 downto 0) := x"00";
        y    : out std_logic_vector(7 downto 0);
        check_1 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_lib_map_golden is
  signal y_s, e : std_logic_vector(7 downto 0);
  signal s : unsigned(8 downto 0);
begin
  u : entity work.wrap port map (a => a, b => b, y => y_s);
  y <= y_s;
  s <= resize(unsigned(a), 9) + resize(unsigned(b), 9);
  e <= std_logic_vector(to_unsigned(150, 8)) when s > 150 else std_logic_vector(s(7 downto 0));
  check_1 <= y_s = e;
end architecture;
