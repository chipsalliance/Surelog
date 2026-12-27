-- TranslateVhd2Sv: a package with a record, an enumeration and a constant.
library ieee;
use ieee.std_logic_1164.all;

package types_pkg is
  constant LANES : integer := 2;
  type mode_t is (M_PASS, M_ADD, M_XOR, M_HOLD);
  type pair_t is record
    lo : std_logic_vector(3 downto 0);
    hi : std_logic_vector(3 downto 0);
  end record;
end package;
