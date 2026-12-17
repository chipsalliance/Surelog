-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlSynth/synth/view02 (pkg_view02.vhdl and view02.vhdl, GHDL
-- testsuite, GPL-2.0-or-later).
-- VHDL-2019: a mode view whose element is a nested RECORD (data :
-- inner_t) given one mode for the whole element (`data : out`), written
-- field by field (m.data.a, m.data.b), and the 'converse alias of that
-- view on a second entity that reads the nested fields.  The upstream
-- checked the names of GHDL's synthesized signals; here a new top binds
-- both entities to one record signal, and check_<n> ports are TRUE for
-- every input value.
library ieee;
use ieee.std_logic_1164.all;

package view02_pkg is
  type inner_t is record
    a : std_logic;
    b : std_logic;
  end record;

  type outer_t is record
    ctrl : std_logic;
    data : inner_t;
  end record;

  view outer_master_view of outer_t is
    ctrl : out;
    data : out;
  end view outer_master_view;

  alias outer_slave_view is outer_master_view'converse;
end package;

library ieee;
use ieee.std_logic_1164.all;
use work.view02_pkg.all;

entity view02 is
  port (
    inp_ctrl   : in  std_logic;
    inp_data_a : in  std_logic;
    inp_data_b : in  std_logic;
    m          :     view outer_master_view);
end;

architecture rtl of view02 is
begin
  m.ctrl   <= inp_ctrl;
  m.data.a <= inp_data_a;
  m.data.b <= inp_data_b;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use work.view02_pkg.all;

entity view02_sink is
  port (
    s   : view outer_slave_view;
    sel : out std_logic;
    d   : out inner_t);
end;

architecture rtl of view02_sink is
begin
  sel <= s.data.a when s.ctrl = '1' else s.data.b;
  d   <= s.data;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use work.view02_pkg.all;

entity view02_top is
  port (
    ctrl, a, b : in  std_logic := '0';
    sel        : out std_logic;
    check_1, check_2 : out boolean);
end;

architecture rtl of view02_top is
  signal w     : outer_t;
  signal sel_s : std_logic;
  signal d     : inner_t;
begin
  src : entity work.view02
    port map (inp_ctrl => ctrl, inp_data_a => a, inp_data_b => b, m => w);
  snk : entity work.view02_sink
    port map (s => w, sel => sel_s, d => d);
  sel <= sel_s;
  check_1 <= w.ctrl = ctrl and w.data.a = a and w.data.b = b and
             d.a = a and d.b = b;
  check_2 <= sel_s = a when ctrl = '1' else sel_s = b;
end architecture rtl;
