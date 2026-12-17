-- MixedLangCob sv_top_vhdl_port_defaults: a VHDL entity whose generics
-- and input ports have DEFAULT values.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity def_ent is
  generic (OFS  : natural := 3;
           INV  : boolean := false);
  port (a   : in  std_logic_vector(7 downto 0);
        b   : in  std_logic_vector(7 downto 0) := x"10";
        en  : in  std_logic := '1';
        y   : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of def_ent is
  signal s : std_logic_vector(7 downto 0);
begin
  s <= std_logic_vector(unsigned(a) + unsigned(b) + OFS) when en = '1' else a;
  y <= not s when INV else s;
end architecture;
