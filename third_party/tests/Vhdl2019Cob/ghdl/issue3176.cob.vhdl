-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3176/ent.vhdl (GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: a mode view and its 'converse alias passed WHOLE down a
-- hierarchy: an entity whose two ports are the master and the slave
-- view hands each one to a sub-entity's view port, and the top binds
-- BOTH ports to ONE record signal, so the slave sub-entity drives what
-- the master sub-entity reads and vice versa.  The upstream record had
-- only `ready`, driven to '1' by the slave and asserted by the master;
-- here a data element travels the other way, the values come from `in`
-- ports, what each sub-entity reads is an `out` port, and check_<n>
-- ports are TRUE for every input value.
library ieee;
  use ieee.std_logic_1164.all;

package axis_pkg is

  type axis_rec_type is record
    ready : std_logic;
    data  : std_logic_vector(7 downto 0);
  end record axis_rec_type;

  view axis_master_view of axis_rec_type is
    ready : in;
    data  : out;
  end view axis_master_view;

  alias axis_slave_view is axis_master_view'converse;

end package axis_pkg;

package body axis_pkg is

end package body;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity axis_master_sim is
  port (
    din    : in    std_logic_vector(7 downto 0);
    rdy_o  : out   std_logic;
    m_axis : view  axis_master_view
  );
end entity axis_master_sim;

architecture simulation of axis_master_sim is

begin

  m_axis.data <= din;
  rdy_o       <= m_axis.ready;

end architecture simulation;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity axis_slave_sim is
  port (
    rin    : in    std_logic;
    dout   : out   std_logic_vector(7 downto 0);
    s_axis : view  axis_slave_view
  );
end entity axis_slave_sim;

architecture simulation of axis_slave_sim is

begin

  s_axis.ready <= rin;
  dout         <= s_axis.data;

end architecture simulation;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity axis_sim is
  port (
    din    : in    std_logic_vector(7 downto 0);
    rin    : in    std_logic;
    rdy_o  : out   std_logic;
    dout   : out   std_logic_vector(7 downto 0);
    m_axis : view  axis_master_view;
    s_axis : view  axis_slave_view
  );
end entity axis_sim;

architecture simulation of axis_sim is

begin

  axis_master_sim_inst : entity work.axis_master_sim
    port map (
      din    => din,
      rdy_o  => rdy_o,
      m_axis => m_axis
    );

  axis_slave_sim_inst : entity work.axis_slave_sim
    port map (
      rin    => rin,
      dout   => dout,
      s_axis => s_axis
    );

end architecture simulation;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity issue3176 is
  port (
    din   : in  std_logic_vector(7 downto 0) := x"00";
    rin   : in  std_logic := '0';
    rdy_o : out std_logic;
    dout  : out std_logic_vector(7 downto 0);
    check_1, check_2 : out boolean
  );
end entity issue3176;

architecture simulation of issue3176 is

  signal tx_axis : axis_rec_type;
  signal rdy_s   : std_logic;
  signal dout_s  : std_logic_vector(7 downto 0);

begin

  axis_sim_inst : entity work.axis_sim
    port map (
      din    => din,
      rin    => rin,
      rdy_o  => rdy_s,
      dout   => dout_s,
      m_axis => tx_axis,
      s_axis => tx_axis
    );

  rdy_o <= rdy_s;
  dout  <= dout_s;

  check_1 <= rdy_s = rin and tx_axis.ready = rin;
  check_2 <= dout_s = din and tx_axis.data = din;

end architecture simulation;
