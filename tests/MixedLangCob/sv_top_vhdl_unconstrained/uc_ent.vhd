-- MixedLangCob sv_top_vhdl_unconstrained: a VHDL entity with
-- UNCONSTRAINED vector ports, whose widths come from the SystemVerilog
-- actuals.  'length, 'high and 'range read those widths.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity uc_ent is
  port (d   : in  std_logic_vector;
        q   : out std_logic_vector;
        len : out std_logic_vector(7 downto 0);
        msb : out std_logic);
end entity;

architecture rtl of uc_ent is
begin
  g : for i in d'range generate
    q(i) <= not d(i);
  end generate;
  len <= std_logic_vector(to_unsigned(d'length, 8));
  msb <= d(d'high);
end architecture;
