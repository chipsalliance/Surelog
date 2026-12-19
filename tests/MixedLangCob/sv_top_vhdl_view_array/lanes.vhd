-- MixedLangCob sv_top_vhdl_view_array: a VHDL package with a record, a
-- constrained array of it and a mode view, and an entity whose port is an
-- ARRAY MODE VIEW of that array (`view (lane_master) of lane_arr`): each
-- lane's req is driven from the entity's input, its ack read back.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package lane_pkg is
  type lane_t is record
    req : std_logic_vector(3 downto 0);
    ack : std_logic;
  end record;
  type lane_arr is array (0 to 3) of lane_t;
  view lane_master of lane_t is
    req : out;
    ack : in;
  end view;
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.lane_pkg.all;
entity lane_src is
  port (x : in std_logic_vector(15 downto 0);
        p : view (lane_master) of lane_arr;
        n_ack : out natural range 0 to 4);
end entity;
architecture rtl of lane_src is
begin
  g : for i in 0 to 3 generate
    p(i).req <= x(4 * i + 3 downto 4 * i) when p(i).ack = '1'
                else not x(4 * i + 3 downto 4 * i);
  end generate;
  process (all) is
    variable n : natural range 0 to 4;
  begin
    n := 0;
    for i in p'range loop
      if p(i).ack = '1' then
        n := n + 1;
      end if;
    end loop;
    n_ack <= n;
  end process;
end architecture;
