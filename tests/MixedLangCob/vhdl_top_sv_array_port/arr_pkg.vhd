-- MixedLangCob vhdl_top_sv_array_port: the VHDL package whose array
-- types the SV module uses at its ports.
library ieee;
use ieee.std_logic_1164.all;
package arr_pkg is
  subtype byte_t is std_logic_vector(7 downto 0);
  type word_arr is array (0 to 3) of byte_t;
end package;
