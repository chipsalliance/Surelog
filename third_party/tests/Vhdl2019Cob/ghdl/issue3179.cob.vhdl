-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3179 (ent.vhdl, GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: ONE record signal bound to BOTH the master view port and the
-- slave view port (`alias axis_slave_view is axis_master_view'converse`)
-- of one instance, which passes them on to a master and a slave
-- sub-entity -- an AXI-stream loopback.  The upstream sub-entities were
-- empty and the record's data element unconstrained; here data is 24 bits
-- (so that this case does not repeat issue3173's), the master drives
-- valid and data from `in` ports, the slave answers ready from valid and
-- the parity of data, and the master reads ready back.  The upstream
-- clock and reset ports are kept but unused.  Each check_<n> port is TRUE
-- for every input.
library ieee;
  use ieee.std_logic_1164.all;

package axis_pkg is

type axis_rec_type is record
  ready : std_logic;
  valid : std_logic;
  data  : std_logic_vector(23 downto 0);
end record axis_rec_type;

view axis_master_view of axis_rec_type is
  ready : in;
  valid : out;
  data  : out;
end view axis_master_view;

alias axis_slave_view is axis_master_view'converse;

end package axis_pkg;

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity axis_master_sim is
  port (
    clk_i  : in    std_logic;
    rst_i  : in    std_logic;
    v_i    : in    std_logic;
    d_i    : in    std_logic_vector(23 downto 0);
    rdy_o  : out   std_logic;
    m_axis : view  axis_master_view
  );
end entity axis_master_sim;

architecture simulation of axis_master_sim is
begin
  m_axis.valid <= v_i;
  m_axis.data  <= d_i;
  rdy_o <= m_axis.ready;
end architecture simulation;

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity axis_slave_sim is
  port (
    clk_i  : in    std_logic;
    rst_i  : in    std_logic;
    s_axis : view  axis_slave_view
  );
end entity axis_slave_sim;

architecture simulation of axis_slave_sim is
begin
  s_axis.ready <= s_axis.valid and not (xor s_axis.data);
end architecture simulation;

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity axis_sim is
  port (
    clk_i  : in    std_logic;
    rst_i  : in    std_logic;
    v_i    : in    std_logic;
    d_i    : in    std_logic_vector(23 downto 0);
    rdy_o  : out   std_logic;
    m_axis : view  axis_master_view;
    s_axis : view  axis_slave_view
  );
end entity axis_sim;

architecture simulation of axis_sim is
begin

  axis_master_sim_inst : entity work.axis_master_sim
    port map (
      clk_i  => clk_i,
      rst_i  => rst_i,
      v_i    => v_i,
      d_i    => d_i,
      rdy_o  => rdy_o,
      m_axis => m_axis
    );

  axis_slave_sim_inst : entity work.axis_slave_sim
    port map (
      clk_i  => clk_i,
      rst_i  => rst_i,
      s_axis => s_axis
    );

end architecture simulation;

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity issue3179 is
  port (
    clk     : in  std_logic := '0';
    rst     : in  std_logic := '0';
    v       : in  std_logic := '0';
    d       : in  std_logic_vector(23 downto 0) := (others => '0');
    rdy     : out std_logic;
    check_1, check_2, check_3 : out boolean
  );
end entity issue3179;

architecture simulation of issue3179 is
  signal tx_axis : axis_rec_type;
  signal rdy_i : std_logic;
begin

  axis_sim_inst : entity work.axis_sim
    port map (
      clk_i  => clk,
      rst_i  => rst,
      v_i    => v,
      d_i    => d,
      rdy_o  => rdy_i,
      m_axis => tx_axis,
      s_axis => tx_axis
    );

  rdy <= rdy_i;
  check_1 <= tx_axis.valid = v and tx_axis.data = d;
  check_2 <= tx_axis.ready = (v and not (xor d));
  check_3 <= rdy_i = tx_axis.ready;
end architecture simulation;
