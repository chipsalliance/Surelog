-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlSynth/synth/view01 (axis_pkg.vhdl, view01.vhdl, view02.vhdl and
-- view03.vhdl, GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: a 'converse view port, and ARRAY view ports over an
-- ascending (1 to 2) and a descending (2 downto 1) index range, each
-- element written by its index.  A new top instantiates the three
-- entities, and check_<n> ports observe what each one drives through its
-- view: TRUE for every input value.
-- EXPECTED TO FAIL: check_2 and check_3 are not proven on read_uhdm's
-- netlist: an array view port's element writes are not rebased on the
-- array's index range (a read_uhdm defect, not Surelog's).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package axis_pkg is

  type axis_rec_type is record
    ready : std_logic;
    valid : std_logic;
    data  : std_logic_vector(31 downto 0);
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

entity view01 is
  port (
    clk_i   : in std_logic;
    rst_i   : in std_logic;
    s_axis  :    view axis_slave_view
    );
end;

architecture synthesis of view01 is
begin
  s_axis.ready <= '0';
end architecture synthesis;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

library work;
use work.axis_pkg.all;

entity view02 is
  port (
    clk_i   : in std_logic;
    rst_i   : in std_logic;
    s_axis  :    view (axis_slave_view) of axis_rec_array(1 to 2);
    );
end;

architecture synthesis of view02 is
begin
  s_axis (1).ready <= '0';
  s_axis (2).ready <= '1';
end architecture synthesis;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

library work;
use work.axis_pkg.all;

entity view03 is
  port (
    clk_i   : in std_logic;
    rst_i   : in std_logic;
    s_axis  :    view (axis_slave_view) of axis_rec_array(2 downto 1);
    );
end;

architecture behav of view03 is
begin
  s_axis (1).ready <= '0';
  s_axis (2).ready <= '1';
end architecture behav;

library ieee;
use ieee.std_logic_1164.all;

library work;
use work.axis_pkg.all;

entity view01_top is
  port (
    valid   : in  std_logic_vector(1 to 2) := "00";
    ready_o : out std_logic_vector(0 to 4);
    check_1, check_2, check_3 : out boolean
  );
end entity;

architecture synthesis of view01_top is
  signal a : axis_rec_type;
  signal b : axis_rec_array(1 to 2);
  signal c : axis_rec_array(2 downto 1);
begin
  a.valid <= valid(1);
  a.data <= x"00000000";
  b(1).valid <= valid(1);
  b(2).valid <= valid(2);
  b(1).data <= x"00000001";
  b(2).data <= x"00000002";
  c(1).valid <= valid(1);
  c(2).valid <= valid(2);
  c(1).data <= x"00000001";
  c(2).data <= x"00000002";

  u1 : entity work.view01 port map (clk_i => '0', rst_i => '0', s_axis => a);
  u2 : entity work.view02 port map (clk_i => '0', rst_i => '0', s_axis => b);
  u3 : entity work.view03 port map (clk_i => '0', rst_i => '0', s_axis => c);

  ready_o <= (a.ready, b(1).ready, b(2).ready, c(1).ready, c(2).ready);

  check_1 <= a.ready = '0';
  check_2 <= b(1).ready = '0' and b(2).ready = '1';
  check_3 <= c(1).ready = '0' and c(2).ready = '1';
end architecture;
