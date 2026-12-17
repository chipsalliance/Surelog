-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3183 (ent.vhdl, GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: a master, a pass-through stage and a slave connected through
-- MODE-VIEW ports (a view and its 'converse alias): the master drives its
-- view's out elements (data through an aggregate over `m_axis.data'range`)
-- and reads ready, the stage copies ready back and valid / data forward,
-- the slave drives ready and reads valid / data.  The record's data
-- element is constrained here (upstream: std_logic_vector, sized at the
-- signals; see issue3172 for that shape), and the upstream
-- `wait until rst = '0'` assertions become check_<n> ports.  The values
-- come from `in` ports, and each check_<n> port is TRUE for every input.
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

alias axis_slave_view is axis_master_view'converse;

end package axis_pkg;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity axis_master_sim is
  port (
    en_i   : in    std_logic;
    d_i    : in    std_logic_vector(7 downto 0);
    rdy_o  : out   std_logic;
    m_axis : view  axis_master_view
  );
end entity axis_master_sim;

architecture simulation of axis_master_sim is

begin

  m_axis.valid <= en_i;
  m_axis.data  <= d_i when en_i = '1' else (m_axis.data'range => '0');
  rdy_o        <= m_axis.ready;

end architecture simulation;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity axis_slave_sim is
  port (
    rdy_i  : in    std_logic;
    valid_o : out  std_logic;
    or_o   : out   std_logic;
    s_axis : view  axis_slave_view
  );
end entity axis_slave_sim;

architecture simulation of axis_slave_sim is

begin

  s_axis.ready <= rdy_i;
  valid_o      <= s_axis.valid;
  or_o         <= or(s_axis.data);

end architecture simulation;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity axis_pause is
  port (
    s_axis : view  axis_slave_view;
    m_axis : view  axis_master_view
  );
end entity axis_pause;

architecture simulation of axis_pause is

begin

  s_axis.ready <= m_axis.ready;
  m_axis.valid <= s_axis.valid;
  m_axis.data  <= s_axis.data;

end architecture simulation;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity issue3183 is
  port (
    en  : in  std_logic := '0';
    rdy : in  std_logic := '0';
    d   : in  std_logic_vector(7 downto 0) := x"00";
    check_1, check_2, check_3 : out boolean
  );
end entity issue3183;

architecture simulation of issue3183 is

  signal tx_axis : axis_rec_type;
  signal rx_axis : axis_rec_type;
  signal rdy_m, valid_s, or_s : std_logic;

begin

  axis_master_sim_inst : entity work.axis_master_sim
    port map (
      en_i   => en,
      d_i    => d,
      rdy_o  => rdy_m,
      m_axis => tx_axis
    );

  axis_slave_sim_inst : entity work.axis_slave_sim
    port map (
      rdy_i   => rdy,
      valid_o => valid_s,
      or_o    => or_s,
      s_axis  => rx_axis
    );

  axis_pause_inst : entity work.axis_pause
    port map (
      s_axis => tx_axis,
      m_axis => rx_axis
    );

  check_1 <= rdy_m = rdy and tx_axis.ready = rdy;
  check_2 <= valid_s = en and rx_axis.valid = en;
  check_3 <= (rx_axis.data = d and or_s = or(d)) when en = '1'
             else (rx_axis.data = x"00" and or_s = '0');

end architecture simulation;
