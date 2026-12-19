-- Oracle of sv_top_vhdl_view_array: top.sv written in VHDL, run under nvc.
-- nvc: lanes.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.lane_pkg.all;

entity sv_top_vhdl_view_array_golden is
  port (x : in std_logic_vector(15 downto 0) := x"0000";
        ack : in std_logic_vector(3 downto 0) := "0000";
        req0 : out std_logic_vector(3 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_view_array_golden is
  signal bus_s : lane_arr;
  signal n_ack : natural range 0 to 4;
  function cnt (v : std_logic_vector) return natural is
    variable n : natural := 0;
  begin
    for i in v'range loop
      if v(i) = '1' then
        n := n + 1;
      end if;
    end loop;
    return n;
  end function;
  function lane (x : std_logic_vector; a : std_logic) return std_logic_vector is
  begin
    if a = '1' then
      return x;
    end if;
    return not x;
  end function;
begin
  g : for i in 0 to 3 generate
    bus_s(i).ack <= ack(i);
  end generate;
  u : entity work.lane_src port map (x => x, p => bus_s, n_ack => n_ack);
  req0 <= bus_s(0).req;
  check_1 <= bus_s(0).req = lane(x(3 downto 0), ack(0))
             and bus_s(3).req = lane(x(15 downto 12), ack(3));
  check_2 <= bus_s(1).req = lane(x(7 downto 4), ack(1))
             and bus_s(2).req = lane(x(11 downto 8), ack(2));
  check_3 <= n_ack = cnt(ack);
end architecture;
