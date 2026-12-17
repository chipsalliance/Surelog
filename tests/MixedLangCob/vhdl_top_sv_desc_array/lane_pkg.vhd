-- MixedLangCob vhdl_top_sv_desc_array: the VHDL package whose
-- DESCENDING array type crosses into SV and back.
library ieee;
use ieee.std_logic_1164.all;
package lane_pkg is
  type lanes_t is array (3 downto 0) of std_logic_vector(7 downto 0);
end package;
