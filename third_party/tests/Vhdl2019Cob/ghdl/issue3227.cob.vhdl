-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlSynth/synth/issue3227 (axis_pkg.vhdl, repro1.vhdl, repro2.vhdl,
-- GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: an entity with a record mode-view port and an ARRAY view
-- port of the 'converse alias over a CONSTRAINED array subtype
-- (view (axis_slave_view) of axis_rec_array(0 to 1) in repro1,
-- (1 downto 0) in repro2), each element written by its index.  A new top
-- instantiates both entities; the values the upstream tops drove come
-- from `in` ports, the record's data element is constrained (8 bits;
-- unconstrained upstream) so that this case does not repeat issue3173's,
-- and each check_<n> port is TRUE for every input.
library ieee;
use ieee.std_logic_1164.all;

package axis_pkg is

  type axis_rec_type is record
    ready : std_logic;
    valid : std_logic;
    data  : std_logic_vector(7 downto 0);
  end record axis_rec_type;

  view axis_master_view of axis_rec_type is
    ready : out;
    valid : in;
    data  : in;
  end view axis_master_view;

  type axis_rec_array is array (natural range <>) of axis_rec_type;

  alias axis_slave_view is axis_master_view'converse;

end package axis_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.axis_pkg.all;

entity repro1_rec2array is
  port (
    m  :  view axis_master_view;
    s : view (axis_slave_view) of axis_rec_array(0 to 1)
    );
end entity;

architecture synthesis of repro1_rec2array is
begin
  m.ready <= s(0).ready;
  s(0).valid <= m.valid;
  s(0).data <= m.data;
  s(1).valid <= '1';
  s(1).data <= not m.data;
end architecture synthesis;

library ieee;
use ieee.std_logic_1164.all;
use work.axis_pkg.all;

entity repro2_rec2array is
  port (
    m  :  view axis_master_view;
    s : view (axis_slave_view) of axis_rec_array(1 downto 0)
    );
end entity;

architecture synthesis of repro2_rec2array is
begin
  m.ready <= s(0).ready;
  s(0).valid <= m.valid;
  s(0).data <= m.data;
  s(1).valid <= '1';
  s(1).data <= not m.data;
end architecture synthesis;

library ieee;
use ieee.std_logic_1164.all;
use work.axis_pkg.all;

entity issue3227 is
  port (valid, r0, r1 : in std_logic := '0';
        data : in std_logic_vector(7 downto 0) := x"00";
        res1, res2 : out std_logic;
        check_1, check_2 : out boolean);
end entity;

architecture synthesis of issue3227 is
  signal a1, a2 : axis_rec_type;
  signal c1 : axis_rec_array(0 to 1);
  signal c2 : axis_rec_array(1 downto 0);
begin
  inst1 : entity work.repro1_rec2array port map (m => a1, s => c1);
  inst2 : entity work.repro2_rec2array port map (m => a2, s => c2);

  c1(0).ready <= r0;
  c1(1).ready <= r1;
  c2(0).ready <= r0;
  c2(1).ready <= r1;
  a1.valid <= valid;
  a2.valid <= valid;
  a1.data <= data;
  a2.data <= data;
  res1 <= a1.ready or c1(0).valid;
  res2 <= a2.ready or c2(0).valid;
  check_1 <= a1.ready = r0 and c1(0).valid = valid and c1(0).data = data
             and c1(1).valid = '1' and c1(1).data = not data;
  check_2 <= a2.ready = r0 and c2(0).valid = valid and c2(0).data = data
             and c2(1).valid = '1' and c2(1).data = not data;
end architecture synthesis;
