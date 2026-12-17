-- MixedLangCob sv_top_vhdl_nested_record: a VHDL package declaring a
-- record whose elements are another record and a descending array of
-- vectors, imported by a SystemVerilog top as a nested packed struct.
library ieee;
use ieee.std_logic_1164.all;

package hdr_pkg is
  type addr_t is record
    hi : std_logic_vector(3 downto 0);
    lo : std_logic_vector(3 downto 0);
  end record;
  type bytes_t is array (1 downto 0) of std_logic_vector(7 downto 0);
  type hdr_t is record
    kind : std_logic_vector(1 downto 0);
    addr : addr_t;
    data : bytes_t;
  end record;
end package;
