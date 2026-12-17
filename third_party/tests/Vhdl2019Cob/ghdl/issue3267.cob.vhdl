-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlSynth/synth/issue3267/top.vhdl (GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: a mode view whose only element is `out`, as the port of an
-- entity that drives the whole element; a check_<n> port observes the
-- value the top reads back from the record signal.
package st_pkg is
  type st_t is record
    data : bit_vector(7 downto 0);
  end record;

  view st_source_v of st_t is
    data : out;
  end view;
end package;

--

use work.st_pkg.all;

entity st_skid is
  port (source : view st_source_v);
end entity;

architecture rtl of st_skid is
begin
  source.data <= x"08";
end architecture;

--

use work.st_pkg.all;

entity issue3267 is
  port (v : out bit_vector(7 downto 0);
        check_1 : out boolean);
end entity;

architecture rtl of issue3267 is
  signal s : st_t;
begin
  st_skid_inst : entity work.st_skid port map (source => s);
  v <= s.data;
  check_1 <= s.data = x"08";
end architecture;
