-- Oracle of sv_top_vhdl_view_slice: top.sv written in VHDL, run under nvc.
-- nvc: slots.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.slot_pkg.all;

entity sv_top_vhdl_view_slice_golden is
  port (x : in std_logic_vector(19 downto 0) := x"00000";
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_view_slice_golden is
  signal s : slot_arr(0 to 4);
  signal n1, n2 : natural range 0 to 15;
  function inc (v : std_logic_vector; k : natural) return std_logic_vector is
  begin
    return std_logic_vector(unsigned(v) + k);
  end function;
begin
  g : for i in 0 to 4 generate
    s(i).d <= x(4 * i + 3 downto 4 * i);
  end generate;
  u1 : entity work.slot_rot generic map (STEP => 1) port map (p => s(0 to 1), n => n1);
  u2 : entity work.slot_rot generic map (STEP => 5) port map (p => s(2 to 4), n => n2);
  check_1 <= s(0).q = inc(x(3 downto 0), 1) and s(1).q = inc(x(7 downto 4), 1);
  check_2 <= s(2).q = inc(x(11 downto 8), 5) and s(3).q = inc(x(15 downto 12), 5)
             and s(4).q = inc(x(19 downto 16), 5);
  check_3 <= n1 = 2 and n2 = 3;
end architecture;
