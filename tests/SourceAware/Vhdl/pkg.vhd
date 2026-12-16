-- pkg.vhd: package and its body in one file
library ieee;
use ieee.std_logic_1164.all;

package Cfg_Pkg is
  constant DEF_W : natural := 4;
  function Inv (x : std_logic_vector) return std_logic_vector;
end package Cfg_Pkg;

package body Cfg_Pkg is
  function Inv (x : std_logic_vector) return std_logic_vector is
  begin
    return not x;
  end function Inv;
end package body Cfg_Pkg;
