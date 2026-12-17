-- Oracle of sv_top_vhdl_two_libraries: top.sv written in VHDL, run under
-- nvc.
-- nvc: --work=liba core_a.vhd --work=libb core_b.vhd --work=work pair.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity sv_top_vhdl_two_libraries_golden is
  port (a, b : in std_logic_vector(7 downto 0) := x"00";
        s, x : out std_logic_vector(7 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_two_libraries_golden is
  signal s_s, x_s, e : std_logic_vector(7 downto 0);
begin
  u : entity work.pair port map (a => a, b => b, s => s_s, x => x_s);
  s <= s_s; x <= x_s;
  e <= std_logic_vector(unsigned(a) + unsigned(b));
  check_1 <= s_s = e and x_s = (a xor b);
end architecture;
