-- MixedLangCob sv_top_vhdl_record_enum: a VHDL package declaring a record
-- and an enumeration, imported by a SystemVerilog top as a packed struct
-- and an enum.
library ieee;
use ieee.std_logic_1164.all;

package pkt_pkg is
  type state_t is (IDLE, RUN, DONE);
  type pkt_t is record
    a : std_logic_vector(3 downto 0);
    b : std_logic;
  end record;
end package;
