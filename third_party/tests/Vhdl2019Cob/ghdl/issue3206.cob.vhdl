-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlSynth/synth/issue3206 (axis_pkg.vhdl and ent2.vhdl, GHDL testsuite,
-- GPL-2.0-or-later).
-- VHDL-2019: a mode-view port whose view names its record type
-- explicitly (`view axis_master_view of axis_rec_type`), beside a
-- 'converse alias view port, wired straight through.  The upstream tb
-- drove constants; here `in` ports drive the views' in elements, and
-- check_<n> ports are TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist: the
-- unconstrained record element of a view port measures one bit in the
-- sub-entity (a read_uhdm defect, not Surelog's; as view3 / issue3173).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package axis_pkg is

  type axis_rec_type is record
    ready : std_logic;
    valid : std_logic;
    data  : std_logic_vector;
  end record axis_rec_type;

  view axis_master_view of axis_rec_type is
    ready : in;
  valid : out;
  data  : out;
end view axis_master_view;

type axis_rec_array is array (natural range <>) of axis_rec_type;


alias axis_slave_view is axis_master_view'converse;

end package axis_pkg;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

library work;
use work.axis_pkg.all;

entity axis_pipe_lite is
  port (
    clk_i   : in std_logic;
    rst_i   : in std_logic;
    s_axis  :    view axis_slave_view;
    m_axis  :    view axis_master_view of axis_rec_type  -- this produces the error
    );
end entity axis_pipe_lite;

architecture synthesis of axis_pipe_lite is
begin
  s_axis.ready <= m_axis.ready;
  m_axis.data <= s_axis.data;
  m_axis.valid <= s_axis.valid;
end architecture synthesis;

library ieee;
use ieee.std_logic_1164.all;

library work;
use work.axis_pkg.all;

entity issue3206 is
  port (
    valid : in  std_logic := '0';
    data  : in  std_logic_vector(7 downto 0) := x"73";
    ready : in  std_logic := '1';
    s_ready, m_valid : out std_logic;
    m_data : out std_logic_vector(7 downto 0);
    check_1, check_2 : out boolean
  );
end entity;

architecture synthesis of issue3206 is
  signal a, b : axis_rec_type(data(7 downto 0));
begin
  a.valid <= valid;
  a.data <= data;
  b.ready <= ready;
  uut: entity work.axis_pipe_lite port map (
    clk_i => '1',
    rst_i => '0',
    s_axis => a, --  OUT: ready, IN: valid, data
    m_axis => b  --  OUT: valid, data; IN: ready
  );
  s_ready <= a.ready;
  m_valid <= b.valid;
  m_data <= b.data;
  check_1 <= a.ready = ready;
  check_2 <= b.valid = valid and b.data = data;
end architecture synthesis;
