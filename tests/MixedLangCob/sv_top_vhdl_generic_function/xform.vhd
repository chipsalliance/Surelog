-- MixedLangCob sv_top_vhdl_generic_function: a VHDL package of bit
-- functions and an entity with a GENERIC FUNCTION defaulted to one of
-- them.
library ieee;
use ieee.std_logic_1164.all;

package bits_pkg is
  function rev (x : std_logic_vector) return std_logic_vector;
  function inv (x : std_logic_vector) return std_logic_vector;
end package;

package body bits_pkg is
  function rev (x : std_logic_vector) return std_logic_vector is
    variable r : std_logic_vector(x'range);
  begin
    for i in x'range loop
      r(i) := x(x'left + x'right - i);
    end loop;
    return r;
  end function;

  function inv (x : std_logic_vector) return std_logic_vector is
  begin
    return not x;
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use work.bits_pkg.all;

entity xform is
  generic (N : positive := 8;
           function f (x : std_logic_vector) return std_logic_vector is rev);
  port (a : in  std_logic_vector(N - 1 downto 0);
        y : out std_logic_vector(N - 1 downto 0));
end entity;

architecture rtl of xform is
begin
  y <= f(a);
end architecture;
