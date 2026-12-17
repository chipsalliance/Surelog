-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3172 (axis_pkg.vhdl and ent.vhdl, GHDL testsuite,
-- GPL-2.0-or-later).
-- VHDL-2019: a CLOCKED pipeline stage whose ports are mode views of a
-- record with an unconstrained element (data : std_logic_vector), the
-- slave side a 'converse alias, read inside a rising_edge process.  A new
-- top drives the views' `in` elements from `in` ports, and check_<n>
-- compares the stage, cycle by cycle, with a reference model written
-- without views: TRUE in every cycle (both start uninitialized).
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

alias axis_slave_view is axis_master_view'converse;

end package axis_pkg;

package body axis_pkg is

end package body;



library ieee;
  use ieee.std_logic_1164.all;
  use ieee.numeric_std.all;

library work;
  use work.axis_pkg.all;

entity axis_pipe_lite is
  port (
    clk_i  : in    std_logic;
    rst_i  : in    std_logic;
    s_axis : view  axis_slave_view;
    m_axis : view  axis_master_view
  );
end entity axis_pipe_lite;

architecture synthesis of axis_pipe_lite is

begin

  s_axis.ready <= m_axis.ready or not m_axis.valid;

  m_proc : process (clk_i)
  begin
    if rising_edge(clk_i) then
      if s_axis.ready then
        m_axis.data  <= s_axis.data;
        m_axis.valid <= s_axis.valid;
      end if;

      if rst_i then
        m_axis.valid <= '0';
      end if;
    end if;
  end process m_proc;

end architecture synthesis;

-- ---------------------------------------------------------------------------------------

library ieee;
  use ieee.std_logic_1164.all;

library work;
  use work.axis_pkg.all;

entity issue3172 is
  port (
    clk_i   : in  std_logic := '0';
    rst_i   : in  std_logic := '1';
    s_valid : in  std_logic := '0';
    s_data  : in  std_logic_vector(7 downto 0) := x"00";
    m_ready : in  std_logic := '0';
    s_ready : out std_logic;
    m_valid : out std_logic;
    m_data  : out std_logic_vector(7 downto 0);
    check_1, check_2 : out boolean
  );
end entity issue3172;

architecture synthesis of issue3172 is
  signal s, m : axis_rec_type(data(7 downto 0));
  -- the reference model: the same stage, without views
  signal r_valid : std_logic;
  signal r_data  : std_logic_vector(7 downto 0);
  signal r_ready : std_logic;
begin

  s.valid <= s_valid;
  s.data  <= s_data;
  m.ready <= m_ready;

  u : entity work.axis_pipe_lite
    port map (
      clk_i  => clk_i,
      rst_i  => rst_i,
      s_axis => s,
      m_axis => m
    );

  r_ready <= m_ready or not r_valid;

  ref : process (clk_i)
  begin
    if rising_edge(clk_i) then
      if r_ready then
        r_data  <= s_data;
        r_valid <= s_valid;
      end if;
      if rst_i then
        r_valid <= '0';
      end if;
    end if;
  end process ref;

  s_ready <= s.ready;
  m_valid <= m.valid;
  m_data  <= m.data;

  check_1 <= s.ready = r_ready and m.valid = r_valid;
  check_2 <= m.data = r_data or r_valid = '0';

end architecture synthesis;
