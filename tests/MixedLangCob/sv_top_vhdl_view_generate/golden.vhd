-- Oracle of sv_top_vhdl_view_generate: top.sv written in VHDL, run under nvc.
-- nvc: chan.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.chan_pkg.all;

entity sv_top_vhdl_view_generate_golden is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        y : in std_logic_vector(7 downto 0) := x"00";
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_view_generate_golden is
  type ch_arr is array (0 to 3) of ch_t;
  signal ch : ch_arr;
  function yx (y : std_logic_vector; i : natural) return unsigned is
  begin
    return resize(unsigned(y xor std_logic_vector(to_unsigned(i, 8))), 9);
  end function;
begin
  g : for i in 0 to 3 generate
    ch(i).a <= x;
    ch(i).b <= y xor std_logic_vector(to_unsigned(i, 8));
    u : entity work.chan_add generic map (K => 3 * i) port map (p => ch(i));
  end generate;
  check_1 <= unsigned(ch(0).s) = resize(unsigned(x), 9) + yx(y, 0)
             and unsigned(ch(1).s) = resize(unsigned(x), 9) + yx(y, 1) + 3;
  check_2 <= unsigned(ch(2).s) = resize(unsigned(x), 9) + yx(y, 2) + 6
             and unsigned(ch(3).s) = resize(unsigned(x), 9) + yx(y, 3) + 9;
  check_3 <= (ch(0).gt = '1') = (unsigned(x) > unsigned(y))
             and (ch(3).gt = '1') = (unsigned(x) > unsigned(y xor x"03"));
end architecture;
