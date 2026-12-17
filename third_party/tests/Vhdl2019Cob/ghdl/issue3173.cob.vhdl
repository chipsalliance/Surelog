-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3173/ent.vhdl (GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: a mode view port with an UNCONSTRAINED element
-- (data : std_logic_vector) passed WHOLE to a sub-entity's view port
-- (m_axis => m_axis), the sub-entity reading the element's range
-- (m_axis.data'range).  A new top constrains the record, drives the
-- view's `in` element from an `in` port, and a check_<n> port observes
-- what the instance drives.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist,
-- because of a read_uhdm defect (the unconstrained element of a record port measures
-- one bit in the sub-entity).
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

alias axis_slave_view is axis_master_view'converse;

end package axis_pkg;

package body axis_pkg is

end package body;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;
  use ieee.numeric_std_unsigned.all;

library work;
  use work.axis_pkg.all;

entity axis_master_sim is
  port (
    clk_i  : in    std_logic;
    rst_i  : in    std_logic;
    m_axis : view  axis_master_view
  );
end entity axis_master_sim;

architecture simulation of axis_master_sim is

begin

  m_axis.data  <= (m_axis.data'range => '0');
  m_axis.valid <= m_axis.ready;

end architecture simulation;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;
  use ieee.numeric_std.all;

library work;
  use work.axis_pkg.all;

entity axis_sim is
  port (
    clk_i  : in    std_logic;
    rst_i  : in    std_logic;
    m_axis : view  axis_master_view
  );
end entity axis_sim;

architecture simulation of axis_sim is

begin

  axis_master_sim_inst : entity work.axis_master_sim
    port map (
      clk_i  => clk_i,
      rst_i  => rst_i,
      m_axis => m_axis    -- this is the offending line
    ); -- axis_master_sim_inst : entity work.axis_master_sim

end architecture simulation;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity issue3173 is
  port (
    ready   : in  std_logic := '0';
    valid_o : out std_logic;
    data_o  : out std_logic_vector(7 downto 0);
    check_1 : out boolean
  );
end entity issue3173;

architecture synthesis of issue3173 is
  signal m : axis_rec_type(data(7 downto 0));
begin

  m.ready <= ready;

  axis_sim_inst : entity work.axis_sim
    port map (
      clk_i  => '0',
      rst_i  => '0',
      m_axis => m
    );

  valid_o <= m.valid;
  data_o  <= m.data;
  check_1 <= m.valid = ready and m.data = x"00";

end architecture synthesis;
