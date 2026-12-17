-- MixedLangCob sv_top_vhdl_mode_view: a VHDL-2019 entity whose ports are
-- MODE VIEWS of a record from a VHDL package (a master view and its
-- 'converse), passing the bus through and adding one to the data.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package bus_pkg is
  type bus_t is record
    req  : std_logic;
    data : std_logic_vector(7 downto 0);
    ack  : std_logic;
  end record;
  view bus_master of bus_t is
    req, data : out;
    ack : in;
  end view;
  alias bus_slave is bus_master'converse;
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.bus_pkg.all;
entity bus_ent is
  port (s : view bus_slave; m : view bus_master);
end entity;
architecture rtl of bus_ent is
begin
  m.req  <= s.req;
  m.data <= std_logic_vector(unsigned(s.data) + 1);
  s.ack  <= m.ack;
end architecture;
