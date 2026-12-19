-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlSynth/synth/issue3215/tb.vhdl (GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: three view port forms on one entity -- `view
-- axis_slave_view` (a 'converse alias), `view axis_master_view of
-- axis_rec_type` (the record named explicitly) and the array form
-- `view (axis_master_view) of axis_rec_array` -- with unconstrained
-- elements constrained by the actuals, an element of the array actual
-- (c(0)) bound to a second view port, and a for-generate over the array
-- port.  The upstream output is kept; check_<n> ports observe what the
-- instance drives.
-- EXPECTED TO FAIL: check_2 is not proven on read_uhdm's netlist: the
-- port s_axis, whose actual is the array element c(0), keeps the
-- unconstrained record type, so its data element is one bit wide
-- (Surelog #4734).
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

package body axis_pkg is

end package body;


-----------------------------------------------------------------------------------------

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

library work;
use work.axis_pkg.all;

entity axis_pipe_lite is
  port (
    clk_i   : in std_logic;
    rst_i   : in std_logic;
    s_axis  :  view axis_slave_view;
    m_axis  :    view axis_master_view of axis_rec_type;  -- this produces the error
    mm_axis :    view (axis_master_view) of axis_rec_array -- this is the reason why I found this bug
    );
end entity axis_pipe_lite;

architecture synthesis of axis_pipe_lite is
begin
	s_axis.ready <= '1';
        m_axis.valid <= '0';
        m_axis.data <= (others => '0');
        gen: for i in mm_axis'range generate
          mm_axis(i).valid <= '0';
          mm_axis(i).data <= (others => '0');
        end generate;
end architecture synthesis;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

library work;
use work.axis_pkg.all;

entity issue3215 is
  port (
    signal act : out std_logic;
    check_1, check_2, check_3 : out boolean);
end entity;

architecture synthesis of issue3215 is
  signal b : axis_rec_type(data(7 downto 0));
  signal c : axis_rec_array(7 downto 0)(data(7 downto 0));
begin
  uut: entity work.axis_pipe_lite port map (
    clk_i => '1',
    rst_i => '0',
    s_axis => c(0),
    m_axis => b,
    mm_axis => c
  );

  act <= b.valid or c(0).valid;
  check_1 <= b.valid = '0' and b.data = x"00";
  check_2 <= c(0).ready = '1';
  check_3 <= c(7).valid = '0' and c(3).data = x"00" and c(0).data = x"00";
end architecture synthesis;
