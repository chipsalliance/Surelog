-- MixedLangCob sv_top_vhdl_enum_generic: a VHDL package declaring an
-- enumeration, and an entity whose GENERIC is of that enumeration type
-- (defaulted to op_add) selecting what it computes.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package op_pkg is
  type op_t is (op_add, op_sub, op_xor, op_and);
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.op_pkg.all;

entity alu is
  generic (OP : op_t := op_add; W : positive := 8);
  port (a, b : in  std_logic_vector(W - 1 downto 0);
        y    : out std_logic_vector(W - 1 downto 0);
        code : out natural range 0 to 3);
end entity;

architecture rtl of alu is
begin
  with OP select y <=
    std_logic_vector(unsigned(a) + unsigned(b)) when op_add,
    std_logic_vector(unsigned(a) - unsigned(b)) when op_sub,
    a xor b                                     when op_xor,
    a and b                                     when op_and;
  code <= op_t'pos(OP);
end architecture;
