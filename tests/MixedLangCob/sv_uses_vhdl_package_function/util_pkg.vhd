-- MixedLangCob sv_uses_vhdl_package_function: a VHDL package with a
-- constant and two pure functions (a bit reversal over a loop and a
-- population count), used by a SystemVerilog module.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package util_pkg is
  constant W : natural := 8;
  function rev(x : std_logic_vector(W - 1 downto 0)) return std_logic_vector;
  function ones(x : std_logic_vector(W - 1 downto 0)) return natural;
end package;

package body util_pkg is
  function rev(x : std_logic_vector(W - 1 downto 0)) return std_logic_vector is
    variable r : std_logic_vector(W - 1 downto 0);
  begin
    for i in 0 to W - 1 loop
      r(i) := x(W - 1 - i);
    end loop;
    return r;
  end function;

  function ones(x : std_logic_vector(W - 1 downto 0)) return natural is
    variable n : natural := 0;
  begin
    for i in 0 to W - 1 loop
      if x(i) = '1' then
        n := n + 1;
      end if;
    end loop;
    return n;
  end function;
end package body;
