-- MixedLangCob sv_top_vhdl_record_generic: a VHDL entity whose generic
-- is a RECORD from a VHDL package.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package cfg_pkg is
  type cfg_t is record
    sh  : natural range 0 to 7;
    inv : boolean;
  end record;
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.cfg_pkg.all;
entity xform is
  generic (CFG : cfg_t := (sh => 0, inv => false));
  port (a : in std_logic_vector(7 downto 0); y : out std_logic_vector(7 downto 0));
end entity;
architecture rtl of xform is
  signal r : std_logic_vector(7 downto 0);
begin
  r <= std_logic_vector(rotate_left(unsigned(a), CFG.sh));
  y <= not r when CFG.inv else r;
end architecture;
