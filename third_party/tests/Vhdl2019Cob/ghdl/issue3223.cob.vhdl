-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlSynth/synth/issue3223/tb.vhdl (GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: an entity with a record view port and an ARRAY view port
-- (`view (axis_slave_view) of axis_rec_array`, unconstrained, bound to a
-- (7 downto 0) array), instantiated twice: once by the top, and once
-- inside a second entity that passes its own view port down and binds
-- the array port to a LOCAL array signal; the top binds an ELEMENT of
-- its array signal (c(0)) to that second entity's view port.  The
-- upstream left the signals undriven; here `in` ports drive every `in`
-- element, the record's data element is constrained (8 bits;
-- unconstrained upstream) so that this case does not repeat issue3173's,
-- and check_<n> ports are TRUE for every input value.
-- EXPECTED TO FAIL: check_1 and check_3 are not proven on read_uhdm's
-- netlist: the unconstrained array view port measures one element in the
-- sub-entity (uhdm2rtlil #2212).
library ieee;
use ieee.std_logic_1164.all;

package axis_pkg is

  type axis_rec_type is record
    ready : std_logic;
    valid : std_logic;
    data  : std_logic_vector(7 downto 0);
  end record axis_rec_type;

  view axis_master_view of axis_rec_type is
    ready : out;
  valid : in;
  data  : in;
end view axis_master_view;

type axis_rec_array is array (natural range <>) of axis_rec_type;


alias axis_slave_view is axis_master_view'converse;

end package axis_pkg;

package body axis_pkg is

end package body;


library ieee;
use ieee.std_logic_1164.all;

use work.axis_pkg.all;

entity rec2array is
  port (
    m  :  view axis_master_view;
    s : view (axis_slave_view) of axis_rec_array
    );
end entity;

architecture synthesis of rec2array is
begin
    m.ready <= s(0).ready;
    s(0).valid <= m.valid;
    s(0).data <= m.data;
    g : for i in 1 to s'high generate
      s(i).valid <= '0';
      s(i).data <= not m.data;
    end generate;
end architecture synthesis;



library ieee;
use ieee.std_logic_1164.all;

use work.axis_pkg.all;

entity inner0 is
  port (
    rdy : in std_logic;
    v0  : out std_logic;
    d7  : out std_logic_vector(7 downto 0);
    m  :  view axis_master_view
    );
end entity;

architecture synthesis of inner0 is
  signal c : axis_rec_array(7 downto 0);
begin
  reg2array_inst : entity work.rec2array port map ( -- synthesis works without this instance
    m => m,
    s => c
  );
  g : for i in c'range generate
    c(i).ready <= rdy when i = 0 else '0';
  end generate;
  v0 <= c(0).valid;
  d7 <= c(7).data;
end architecture synthesis;

library ieee;
use ieee.std_logic_1164.all;

use work.axis_pkg.all;

entity issue3223 is
  port (
    a_valid : in std_logic := '0';
    a_data  : in std_logic_vector(7 downto 0) := x"00";
    rdy_in  : in std_logic := '0';
    a_ready : out std_logic;
    check_1, check_2, check_3 : out boolean
  );
end entity;

architecture synthesis of issue3223 is
  signal a : axis_rec_type;
  signal c : axis_rec_array(7 downto 0);
  signal v0 : std_logic;
  signal d7 : std_logic_vector(7 downto 0);
begin
  a.valid <= a_valid;
  a.data  <= a_data;
  g : for i in 1 to 7 generate
    c(i).ready <= '1';
  end generate;

  reg2array_inst : entity work.rec2array port map (
    m => a,
    s => c
  );
  -- c(0): valid / data driven by reg2array_inst, ready by inner0_inst
  inner0_inst: entity work.inner0 port map (
      rdy => rdy_in,
      v0 => v0,
      d7 => d7,
      m => c(0)
  );

  a_ready <= a.ready;
  check_1 <= c(0).valid = a_valid and c(0).data = a_data and
             c(3).valid = '0' and c(7).data = not a_data;
  check_2 <= c(0).ready = rdy_in and a.ready = rdy_in;
  check_3 <= v0 = a_valid and d7 = not a_data;
end architecture synthesis;
