-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3203 (axis.vhdl, GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: the three forms of a MODE-VIEW port indication -- a 'converse
-- alias, a view followed by its record type (`view axis_master_view of
-- axis_rec_type`), and an ARRAY VIEW (`view (axis_master_view) of
-- axis_rec_array`) -- on one entity.  The stage, empty upstream, sends
-- s_axis to m_axis and to both elements of mm_axis, and ANDs the readies
-- back.  The record's data element is constrained here (upstream:
-- std_logic_vector).  The values come from `in` ports, and each check_<n>
-- port is TRUE for every input.
-- EXPECTED TO FAIL: check_1 and check_3 are not proven on read_uhdm's
-- netlist: the unconstrained array view port measures one element
-- (uhdm2rtlil #2212).
library ieee;
use ieee.std_logic_1164.all;

package axis_pkg is

  type axis_rec_type is record
    ready : std_logic;
    valid : std_logic;
    data  : std_logic_vector(7 downto 0);
  end record axis_rec_type;

  view axis_master_view of axis_rec_type is
    ready : in;
  valid : out;
  data  : out;
end view axis_master_view;

type axis_rec_array is array (natural range <>) of axis_rec_type;


alias axis_slave_view is axis_master_view'converse;

end package axis_pkg;

package body axis_pkg is

end package body;


-----------------------------------------------------------------------------------------

library ieee;
use ieee.std_logic_1164.all;

library work;
use work.axis_pkg.all;

entity axis_pipe_lite is
  port (
    s_axis  :    view axis_slave_view;
    m_axis  :    view axis_master_view of axis_rec_type;
    mm_axis :    view (axis_master_view) of axis_rec_array
    );
end entity axis_pipe_lite;

architecture synthesis of axis_pipe_lite is
begin
  m_axis.valid <= s_axis.valid;
  m_axis.data  <= s_axis.data;
  g : for i in mm_axis'range generate
    mm_axis(i).valid <= s_axis.valid;
    mm_axis(i).data  <= not s_axis.data when i = mm_axis'left else s_axis.data;
  end generate;
  s_axis.ready <= m_axis.ready and mm_axis(mm_axis'left).ready
                  and mm_axis(mm_axis'right).ready;
end architecture synthesis;

-----------------------------------------------------------------------------------------

library ieee;
use ieee.std_logic_1164.all;

library work;
use work.axis_pkg.all;

entity issue3203 is
  port (
    valid : in std_logic := '0';
    data  : in std_logic_vector(7 downto 0) := x"00";
    r0, r1, r2 : in std_logic := '0';
    check_1, check_2, check_3 : out boolean
  );
end entity issue3203;

architecture synthesis of issue3203 is
  signal s, m : axis_rec_type;
  signal mm : axis_rec_array(0 to 1);
begin
  s.valid <= valid;
  s.data <= data;
  m.ready <= r0;
  mm(0).ready <= r1;
  mm(1).ready <= r2;
  u : entity work.axis_pipe_lite port map (s_axis => s, m_axis => m, mm_axis => mm);
  check_1 <= s.ready = (r0 and r1 and r2);
  check_2 <= m.valid = valid and m.data = data;
  check_3 <= mm(0).valid = valid and mm(1).valid = valid
             and mm(0).data = not data and mm(1).data = data;
end architecture synthesis;
