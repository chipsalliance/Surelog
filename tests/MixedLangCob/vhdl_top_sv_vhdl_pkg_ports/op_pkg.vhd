-- MixedLangCob vhdl_top_sv_vhdl_pkg_ports: the VHDL package whose
-- enumeration and record type the SV module uses at its ports.
library ieee;
use ieee.std_logic_1164.all;
package op_pkg is
  type op_t is (OP_ADD, OP_SUB, OP_AND, OP_XOR);
  type pair_t is record
    a : std_logic_vector(7 downto 0);
    b : std_logic_vector(7 downto 0);
  end record;
end package;
