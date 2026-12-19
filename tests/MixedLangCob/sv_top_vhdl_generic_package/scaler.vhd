-- MixedLangCob sv_top_vhdl_generic_package: a VHDL GENERIC PACKAGE (a
-- constant and a function of its generics), instantiated inside an
-- entity's architecture with the entity's own generics as actuals, and at
-- library level with fixed actuals.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package sat_gpkg is
  generic (W : positive; LIMIT : natural);
  constant MAX : unsigned(W - 1 downto 0) := to_unsigned(LIMIT, W);
  function sat_add (a, b : unsigned(W - 1 downto 0)) return unsigned;
end package;

package body sat_gpkg is
  function sat_add (a, b : unsigned(W - 1 downto 0)) return unsigned is
    variable s : unsigned(W downto 0);
  begin
    s := resize(a, W + 1) + resize(b, W + 1);
    if s > resize(MAX, W + 1) then
      return MAX;
    end if;
    return s(W - 1 downto 0);
  end function;
end package body;

package sat4 is new work.sat_gpkg generic map (W => 4, LIMIT => 9);

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity scaler is
  generic (W : positive := 8; LIMIT : natural := 200);
  port (a, b : in  std_logic_vector(W - 1 downto 0);
        y    : out std_logic_vector(W - 1 downto 0);
        top  : out boolean);
end entity;

architecture rtl of scaler is
  package sp is new work.sat_gpkg generic map (W => W, LIMIT => LIMIT);
  signal s : unsigned(W - 1 downto 0);
begin
  s <= sp.sat_add(unsigned(a), unsigned(b));
  y <= std_logic_vector(s);
  top <= s = sp.MAX;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sat4_ent is
  port (a, b : in std_logic_vector(3 downto 0);
        y : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of sat4_ent is
begin
  y <= std_logic_vector(work.sat4.sat_add(unsigned(a), unsigned(b)));
end architecture;
