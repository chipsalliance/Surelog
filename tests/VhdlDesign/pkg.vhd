-- Package: constants, an enumeration, a record, an array type, a function.
library ieee;
use ieee.std_logic_1164.all;

package cfg_pkg is
  constant DEPTH : integer := 4;
  type state_t is (IDLE, RUN, DONE);
  subtype byte_t is std_logic_vector(7 downto 0);
  type pair_t is record
    lo : byte_t;
    hi : byte_t;
  end record;
  type mem_t is array (0 to DEPTH - 1) of byte_t;
  function inc(x : integer) return integer;
  function parity(v : std_logic_vector) return std_logic;
end package;

package body cfg_pkg is
  function inc(x : integer) return integer is
  begin
    return x + 1;
  end function;

  function parity(v : std_logic_vector) return std_logic is
    variable p : std_logic := '0';
  begin
    for i in v'range loop
      p := p xor v(i);
    end loop;
    return p;
  end function;
end package body;
