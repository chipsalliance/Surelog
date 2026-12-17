-- MixedLangCob sv_top_vhdl_generic_type: a VHDL entity with a TYPE
-- generic, its ports typed by it.
library ieee;
use ieee.std_logic_1164.all;
entity sel_ent is
  generic (type t);
  port (a, b : in t; sel : in std_logic; y : out t);
end entity;
architecture rtl of sel_ent is
begin
  y <= b when sel = '1' else a;
end architecture;
