-- MixedLangCob sv_top_vhdl_view_generate: a VHDL package with a record and
-- a mode view of it, and an entity whose port is that view (`view ch_v`)
-- with a natural generic K: the entity adds its record's inputs and K.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package chan_pkg is
  type ch_t is record
    a : std_logic_vector(7 downto 0);
    b : std_logic_vector(7 downto 0);
    s : std_logic_vector(8 downto 0);
    gt : std_logic;
  end record;
  view ch_v of ch_t is
    a, b : in;
    s, gt : out;
  end view;
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.chan_pkg.all;
entity chan_add is
  generic (K : natural := 0);
  port (p : view ch_v);
end entity;
architecture rtl of chan_add is
begin
  p.s <= std_logic_vector(resize(unsigned(p.a), 9) + unsigned(p.b) + K);
  p.gt <= '1' when unsigned(p.a) > unsigned(p.b) else '0';
end architecture;
