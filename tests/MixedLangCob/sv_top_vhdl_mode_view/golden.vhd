-- Oracle of sv_top_vhdl_mode_view: top.sv written in VHDL, run under
-- nvc.
-- nvc: bus_ent.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.bus_pkg.all;
entity sv_top_vhdl_mode_view_golden is
  port (req, ack : in std_logic := '0';
        data : in std_logic_vector(7 downto 0) := x"00";
        data_o : out std_logic_vector(7 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_mode_view_golden is
  signal s, m : bus_t;
begin
  s.req <= req;
  s.data <= data;
  m.ack <= ack;
  u : entity work.bus_ent port map (s => s, m => m);
  data_o <= m.data;
  check_1 <= m.req = req and m.data = std_logic_vector(unsigned(data) + 1) and s.ack = ack;
end architecture;
