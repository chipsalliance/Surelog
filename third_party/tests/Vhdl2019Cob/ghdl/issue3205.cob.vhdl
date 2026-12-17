-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3205/ent.vhdl (GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: an ELEMENT of a mode-view port (m_axis.valid, an `out`
-- element of the view) used as the actual of a sub-entity's output port
-- (`outtest => m_axis.valid`), beside a 'converse alias view port.  The
-- upstream left the sub-entity's output undriven; here it drives a value
-- computed from an `in` port, the other view elements are wired through,
-- and a new top drives the views' `in` elements from `in` ports.  The
-- record's data element is constrained here (8 bits; unconstrained
-- upstream) so that this case does not repeat issue3173's.  Each
-- check_<n> port is TRUE for every input.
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

library ieee;
use ieee.std_logic_1164.all;

entity test is
    port ( intest  : in std_logic;
           outtest : out std_logic );
end entity;

architecture test_arch of test is
begin
    outtest <= not intest;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use work.axis_pkg.all;

entity axis_pipe_lite is
    port ( clk_i  : in std_logic;
           rst_i  : in std_logic;
           s_axis : view axis_slave_view;
           m_axis : view axis_master_view );
end entity axis_pipe_lite;

architecture synthesis of axis_pipe_lite is
begin
    test_inst : entity work.test port map (
        intest  => s_axis.valid,
        outtest => m_axis.valid
    );
    s_axis.ready <= m_axis.ready;
    m_axis.data <= s_axis.data;
end architecture synthesis;

library ieee;
use ieee.std_logic_1164.all;
use work.axis_pkg.all;

entity issue3205 is
    port ( s_valid, m_ready : in std_logic := '0';
           s_data : in std_logic_vector(7 downto 0) := x"00";
           m_valid_o : out std_logic;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of issue3205 is
    signal s, m : axis_rec_type;
begin
    s.valid <= s_valid;
    s.data <= s_data;
    m.ready <= m_ready;

    dut : entity work.axis_pipe_lite
        port map ( clk_i => '0', rst_i => '0', s_axis => s, m_axis => m );

    m_valid_o <= m.valid;
    check_1 <= m.valid = not s_valid;
    check_2 <= s.ready = m_ready;
    check_3 <= m.data = s_data;
end architecture;
