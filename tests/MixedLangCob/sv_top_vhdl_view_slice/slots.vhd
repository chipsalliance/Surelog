-- MixedLangCob sv_top_vhdl_view_slice: a VHDL package with a record, an
-- UNCONSTRAINED array of it and a mode view, and an entity whose port is
-- an array mode view of the unconstrained array (`view (slot_v) of
-- slot_arr`): a for generate over p'range, the range of the actual.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package slot_pkg is
  type slot_t is record
    d : std_logic_vector(3 downto 0);
    q : std_logic_vector(3 downto 0);
  end record;
  type slot_arr is array (natural range <>) of slot_t;
  view slot_v of slot_t is
    d : in;
    q : out;
  end view;
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.slot_pkg.all;
entity slot_rot is
  generic (STEP : natural := 1);
  port (p : view (slot_v) of slot_arr;
        n : out natural range 0 to 15);
end entity;
architecture rtl of slot_rot is
begin
  g : for i in p'range generate
    p(i).q <= std_logic_vector(unsigned(p(i).d) + STEP);
  end generate;
  n <= p'length;
end architecture;
