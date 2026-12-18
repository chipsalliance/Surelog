-- Oracle of sv_top_vhdl_interface_refs: top.sv written in VHDL, run under
-- nvc.
-- nvc: refs.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_interface_refs_golden is
  port (x, y : in std_logic_vector(7 downto 0) := x"00";
        p8 : out std_logic_vector(15 downto 0);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_interface_refs_golden is
  signal p4 : std_logic_vector(7 downto 0);
  signal z4 : std_logic_vector(3 downto 0);
  signal p8w : std_logic_vector(11 downto 0);
  signal z8 : std_logic_vector(7 downto 0);
begin
  u4 : entity work.refs generic map (W => 4)
    port map (a => x(3 downto 0), b => y(3 downto 0), c => y(7 downto 4), y => p4, z => z4);
  u8 : entity work.refs generic map (W => 8, W2 => 12, INIT => x"0F", K => 3)
    port map (a => x, b => y, c => x xor y, y => p8w, z => z8);
  p8 <= x"0" & p8w;
  check_1 <= unsigned(p4) = unsigned(x(3 downto 0)) * unsigned(y(3 downto 0)) + 1;
  check_2 <= z4 = (x(3 downto 0) xor y(7 downto 4));
  check_3 <= unsigned(p8w) = resize(unsigned(x) * unsigned(y) + 3, 12);
  check_4 <= z8 = x"0" & y(3 downto 0);
end architecture;
